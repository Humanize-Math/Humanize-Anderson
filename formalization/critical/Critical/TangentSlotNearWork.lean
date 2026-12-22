import Critical.TangentSlotNearLayers
import Critical.TangentSlotNearRatio
import Critical.TangentSlotNearDist
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearWorkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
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

local instance slotNearWorkSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearWorkBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

structure LiveTest (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV)
    (H c r Y κ R : ℝ) : Prop where
  row : HeatRows ((ν₀).restrict ((h₀).safe (indices i))) (d.current hi hk X) (d.site hi).positive Y
  price : ∃ L E : ℝ, SlotSize (d.site hi) (A^3*rad i) L E ∧
    4096*L^11*Real.sqrt E*((H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖) +
      4*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y
  diameter : 20000000*(A^3*rad i) ≤ R
  padding : 20*m.dependency*A*rad i ≤ R

theorem trace_remote (hs : d.DecisionSignals) (h : Regime C N θ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : d.Scalable X H c) (hH : 0 < H)
    {r κ Y T : ℝ} (hh : d.LiveTest hi hk X H c r Y κ R)
    {x y : UnitTorus} (hxy : R/240 ≤ dist x y)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀}
    (hF : ∀ z, LocalLeg (warm_pos (d.site hi).positive) (F z) x r κ (T/(d.site hi).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (d.site hi).positive) (G z) y r κ (T/(d.site hi).S^2)) :
    Capped ((ν₀).restrict ((h₀).safe (indices i))) 128 (d.traceEntry hi hk X F G)
      (legCost hκ T r (d.site hi).S Y R) := by
  obtain ⟨L,E,hb,hfee⟩ := hh.price
  let b := d.site hi
  have hp := b.positive
  have hL : 0 ≤ L := zero_le_one.trans hb.large
  have hh' := d.live_remote hs h hi hk hV hH hb hh.row hh.diameter
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ 4 by norm_num) (mul_nonneg (Real.exp_pos _).le hH.le)))
      (by positivity)).trans hfee)
    hxy hκ hr hu (div_nonneg hT (sq_nonneg _))
    (F:=F) (G:=G) (.of_forall hF) (.of_forall hG)
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  exact (scale_result hp he hh').mono (legCost_one hp hr hκ hh.row.nonneg T R)

theorem trace_nearby (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (h : Regime C N θ) (hθ : 0 < θ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : d.Scalable X H c) (hH : 0 < H)
    (hw : w ∈ Plate β J A) {r F₀ : ℝ} (ht : rad k ≤ r)
    (hu' : s.grid.t (indices i) ≤ r^2)
    (hF₀ : nearThreshold m φ M ≤ F₀) (hr' : Cubic.Warm.zone N F₀ θ (r^2) ≤ R)
    {κ Y T : ℝ} (hh : d.LiveTest hi hk X H c r Y κ R)
    {x y : UnitTorus} (hxy : dist x y ≤ R/240)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀} {Q : Set Z₀} (hQ : Q ⊆ (h₀).safe (indices i))
    (hF : ∀ z, LocalLeg (warm_pos (d.site hi).positive) (F z) x r κ (T/(d.site hi).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (d.site hi).positive) (G z) y r κ (T/(d.site hi).S^2))
    (hF' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (d.site hi).positive) (F z.1 - F z.2) x r κ (T/(d.site hi).S^2 * quietRate κ R r))
    (hG' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (d.site hi).positive) (G z.1 - G z.2) y r κ (T/(d.site hi).S^2 * quietRate κ R r)) :
    Capped ((twins W (testing R x)).restrict (Q ×ˢ Q)) 128
      (fun z => d.traceEntry hi hk X F G z.1 - d.traceEntry hi hk X F G z.2)
      (2*legCost hκ T r (d.site hi).S Y R) := by
  obtain ⟨L,E,hb,hfee⟩ := hh.price
  let b := d.site hi
  have hp := b.positive
  have hq := d.live_nearby hd hs h hθ hi hk hV hH hw
    (ht.trans_eq (Real.sqrt_sq hr.le).symm) hu' hF₀ hr' hh.padding hb hh.row
    hh.diameter hfee hxy hκ hr hu (div_nonneg hT (sq_nonneg _)) hQ hF hG hF' hG'
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  simp only [← mul_sub] at hq
  unfold traceEntry
  simp only [← mul_sub]
  exact (scale_result hp he hq).mono (legCost_two hp hr hκ T Y R).le

end Board
end Gauge
end Critical.Shield.Method.Vary
