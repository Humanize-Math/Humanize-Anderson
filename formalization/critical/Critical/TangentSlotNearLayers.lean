import Critical.TangentSlotNearAmount
import Critical.TangentSlotNearTransport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearLayersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000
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

local instance slotNearLayersSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearLayersBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot


theorem live_remote (hs : d.DecisionSignals) (h : Regime C N θ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : d.Scalable X H c) (hH : 0 < H)
    {E L : ℝ} (hh : SlotSize (d.site hi) (A^3*rad i) L E)
    {r κ Y T : ℝ}
    (hrow : HeatRows ((ν₀).restrict ((h₀).safe (indices i))) (d.current hi hk X) (d.site hi).positive Y)
    (hR : 20000000*(A^3*rad i) ≤ R)
    (hfee : 4096*L^11*Real.sqrt E*(H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ +
      2*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y)
    {x y : UnitTorus} (hxy : R/240 ≤ dist x y)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀}
    (hF : ∀ᵐ z ∂((ν₀).restrict ((h₀).safe (indices i))), LocalLeg (warm_pos (d.site hi).positive) (F z) x r κ T)
    (hG : ∀ᵐ z ∂((ν₀).restrict ((h₀).safe (indices i))), LocalLeg (warm_pos (d.site hi).positive) (G z) y r κ T) :
    Capped ((ν₀).restrict ((h₀).safe (indices i))) 128 (fun z => (((d.site hi).S^3:ℝ):ℂ)*⟪F z,d.current hi hk X z (G z)⟫_ℂ)
      ((T*T)*(radialCost (half_pos hκ)*r^4*(quietRate κ R r*Y))) := by
  refine hrow.suppressed ?_ hκ hr hu hT hT hF hG
  intro u hz
  refine (d.live_single hs h hi hk hV hH hh u ?_).mono hfee
  have hp := dist_triangle x u.1 y
  rw [dist_comm x u.1] at hp
  have ha := s.pos
  have hv := d.fit.pos hi
  linarith only [hR,hz,hxy,hp,dist_triangle u.1 u.2 y,
    show 0 ≤ A^3*rad i by positivity]

theorem live_nearby (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (h : Regime C N θ) (hθ : 0 < θ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hV : d.Scalable X H c) (hH : 0 < H)
    (hw : w ∈ Plate β J A) {S F₀ : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hu' : s.grid.t (indices i) ≤ S)
    (hF₀ : nearThreshold m φ M ≤ F₀) (hr' : Cubic.Warm.zone N F₀ θ S ≤ R)
    (hL : (20*m.dependency)*A*rad i ≤ R)
    {E L : ℝ} (hh : SlotSize (d.site hi) (A^3*rad i) L E)
    {r κ Y T : ℝ}
    (hrow : HeatRows ((ν₀).restrict ((h₀).safe (indices i))) (d.current hi hk X) (d.site hi).positive Y)
    (hR : 20000000*(A^3*rad i) ≤ R)
    (hfee : 4096*L^11*Real.sqrt E*((H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖) +
      4*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y)
    {x y : UnitTorus} (hxy : dist x y ≤ R/240)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀} {Q : Set Z₀} (hQ : Q ⊆ (h₀).safe (indices i))
    (hF : ∀ z, LocalLeg (warm_pos (d.site hi).positive) (F z) x r κ T)
    (hG : ∀ z, LocalLeg (warm_pos (d.site hi).positive) (G z) y r κ T)
    (hF' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (d.site hi).positive) (F z.1 - F z.2) x r κ (T * quietRate κ R r))
    (hG' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (d.site hi).positive) (G z.1 - G z.2) y r κ (T * quietRate κ R r)) :
    Capped ((twins W (testing R x)).restrict (Q ×ˢ Q)) 128
      (fun z => (((d.site hi).S^3:ℝ):ℂ)*⟪F z.1,d.current hi hk X z.1 (G z.1)⟫_ℂ -
        (((d.site hi).S^3:ℝ):ℂ)*⟪F z.2,d.current hi hk X z.2 (G z.2)⟫_ℂ)
      (2*feeRate hκ*r^4*T^2*Y*quietRate κ R r) := by
  have h₁ := Twin.first ν₀ (OffBall.rawInfo W (testing R x)).le
  have h₂ := Twin.second ν₀ (OffBall.rawInfo W (testing R x)).le
  have hb : MeasurableSet ((h₀).safe (indices i)) :=
    (h₀).safe_meas (s.scheduled d.fit d.small hi).bound
  have h₁' := hrow.lift (T:=Q ×ˢ Q) h₁ hb (fun _ hz => hQ hz.1)
  have h₂' := hrow.lift (T:=Q ×ˢ Q) h₂ hb (fun _ hz => hQ hz.2)
  refine h₁'.transferred (F:=fun z => F z.1) (G:=fun z => G z.1)
    (F':=fun z => F z.2) (G':=fun z => G z.2) h₂' ?_ hκ hr hu hT
    (.of_forall fun z => hF z.1) (.of_forall fun z => hG z.2) hF' hG'
  intro u hz
  have ha := s.pos
  have hv := d.fit.pos hi
  have hm : 0 ≤ A^3*rad i := by positivity
  have h₃ : dist u.2 x ≤ R/10 := by
    rw [dist_comm x y] at hxy
    linarith only [hz,hR,hm,hxy,dist_nonneg (x:=u.1) (y:=x),dist_triangle u.2 y x]
  have hc := d.live_double hd hs h hθ hi hk hV hH hw ht hu' hF₀ hr' hL
    (by linarith only [hm,hR]) x u h₃ hh
  have hm' := Measure.restrict_mono (Set.prod_mono hQ hQ)
    (le_refl (twins W (testing R x)))
  have hb' := hfee.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrow.nonneg)
    (quietRate_pos κ R r).le)
  refine ((hc.mono_measure hm').mono hb').major (.of_forall fun z => ?_)
  simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub,le_refl]

end Board
end Gauge
end Critical.Shield.Method.Vary
