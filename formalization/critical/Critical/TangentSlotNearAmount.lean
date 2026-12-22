import Critical.TangentSlotNearCopy
import Critical.TangentSlotNearLaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearAmountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearAmountSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearAmountBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot
open scoped ENNReal

theorem live_measurable (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    AEStronglyMeasurable (d.current hi hk X) ((ν₀).restrict ((h₀).safe (indices i))) := by
  let a := s.scheduled d.fit d.small hi
  have hu : MemLp (d.U hk X (indices i)) ((128:ℕ):ℝ≥0∞)
      ((ν₀).restrict ((h₀).safe (indices i))) := by
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num]
    exact d.U_mem hk X a.bound
  exact (a.blockRow_mem (h₀) (a:=(r₀)) (X:=X) d.room (by decide : (128:ℕ) ≠ 0) hu).1

theorem live_single (hs : d.DecisionSignals) (h : Regime C N θ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : d.Scalable X H c) (hH : 0 < H)
    {E L : ℝ} (hh : SlotSize (d.site hi) (A^3*rad i) L E) (p : Ends)
    (hx : 32769*(A^3*rad i) < dist p.1 p.2) :
    Capped ((ν₀).restrict ((h₀).safe (indices i))) 128
      (fun z => Reading.report (d.site hi).positive (d.current hi hk X z) p)
      (4096*L^11*Real.sqrt E*(H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ +
        2*(Real.exp (c*A)*H))) := by
  let V := H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖
  let C := 4096*L^11*Real.sqrt E
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_one.trans hh.large) _)) (Real.sqrt_nonneg _)
  obtain ⟨Y,hY,hy⟩ := d.live_force hV hi hk
  have hh' : Bound ν₀ 128 (fun _ => V) V :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)))
  have ht := (hh'.add hY (by decide)).scale C
  rw [Real.norm_of_nonneg hC] at ht
  refine ⟨_,ht.mono_measure Measure.restrict_le_self,?_⟩
  apply (ae_restrict_iff' ((h₀).safe_meas (s.scheduled d.fit d.small hi).bound)).mpr
  filter_upwards [d.live_separate hs h hi hk X p hh hH hx, hy] with z hz hv hs'
  exact (hz hs').trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hC)

theorem live_double (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (h : Regime C N θ) (hθ : 0 < θ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : d.Scalable X H c) (hH : 0 < H)
    (hw : w ∈ Plate β J A) {S F : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hu : s.grid.t (indices i) ≤ S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (hL : (20*m.dependency)*A*rad i ≤ R)
    (hM : 32770*(A^3*rad i) ≤ R/10)
    (x : UnitTorus) (p : Ends) (hx : dist p.2 x ≤ R/10)
    {E L : ℝ} (hh : SlotSize (d.site hi) (A^3*rad i) L E) :
    let G := (h₀).safe (indices i)
    Capped ((twins W (testing R x)).restrict (G ×ˢ G)) 128
      (fun z => Reading.report (d.site hi).positive (d.current hi hk X z.1) p -
        Reading.report (d.site hi).positive (d.current hi hk X z.2) p)
      (4096*L^11*Real.sqrt E*((H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖) +
        4*(Real.exp (c*A)*H))) := by
  intro G
  let V := H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖
  let C := 4096*L^11*Real.sqrt E
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_one.trans hh.large) _)) (Real.sqrt_nonneg _)
  obtain ⟨Y,hY,hy⟩ := d.live_force hV hi hk
  let ν := twins W (testing R x)
  have h₁ : MeasurePreserving Prod.fst ν ν₀ := Twin.first ν₀ (OffBall.rawInfo W (testing R x)).le
  have h₂ : MeasurePreserving Prod.snd ν ν₀ := Twin.second ν₀ (OffBall.rawInfo W (testing R x)).le
  have hh' : Bound ν 128 (fun _ => V) V :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)))
  have ht' := (hh'.add ((hY.lift _ h₁).add (hY.lift _ h₂) (by decide)) (by decide)).scale C
  rw [Real.norm_of_nonneg hC,show 2*(Real.exp (c*A)*H)+2*(Real.exp (c*A)*H) =
    4*(Real.exp (c*A)*H) by ring] at ht'
  refine ⟨_,ht'.mono_measure Measure.restrict_le_self,?_⟩
  have hG : MeasurableSet G := (h₀).safe_meas (s.scheduled d.fit d.small hi).bound
  apply (ae_restrict_iff' (hG.prod hG)).mpr
  filter_upwards [d.live_replicate hd hs h hθ hi hk X hw ht hu hF hr hL hM x p hx hh hH,
    h₁.quasiMeasurePreserving.ae hy,h₂.quasiMeasurePreserving.ae hy] with z hz hy₁ hy₂ hv
  exact (hz hv.1 hv.2).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hy₁ hy₂)) hC)

end Board
end Gauge
end Critical.Shield.Method.Vary
