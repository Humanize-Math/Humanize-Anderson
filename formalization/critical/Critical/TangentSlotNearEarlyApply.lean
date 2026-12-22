import Critical.TangentSlotNearEarlyMix
import Critical.TangentSlotNearEarlyShield
import Critical.TangentSlotNearMature
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEarlyApplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearEarlyApplySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearEarlyApplyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



open Shot

theorem early_apply (a : InitialLenses q) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (X : TangentV) (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hsmall : Alarm.Thermal.Slender t) (p : Ends) (Q : Set (ℕ → Ω)) (hQ : MeasurableSet Q)
    (hQ' : Q ⊆ (h₀).safe l) (hr : 20000000*Real.exp t ≤ R) (hr' : R ≤ 1)
    (hc : a.C ≤ R/Real.exp t)
    (hb : s.grid.t (l+1) ≤ 2*(Real.exp t)^2) {L : ℝ} (hL : 1 ≤ L) (hL' : a.C ≤ L)
    (hH : 0 < H)
    (hV : ∀ z, ‖((h₀).stage l).V z‖ ≤ L/(Real.exp t)^2)
    (hv : H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ L*H)
    (hT : Capped ((ν₀).restrict ((h₀).safe l)) 128 (d.supplied X hk l) (L*H/(Real.exp t)^2))
    (he : ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ Q → z.2 ∈ Q →
        ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) p.1) →
          s.potentialAt l w z.1 (v:H₀) = s.potentialAt l w z.2 (v:H₀) ∧
          d.supplied X hk l z.1 (v:H₀) = d.supplied X hk l z.2 (v:H₀)) :
    let V := d.testedMark X hk hl.le ht p
    let B₀ := earlyCost (12*L^2) (initialError a.γ R t) ((Real.exp t)^2) *
      (2*(L*H/(Real.exp t)^2))
    (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
    Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
      (2*B₀) := by
  let y := (h₀).contact hl.le ht
  have ht' : y.S = Real.exp t^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hpos := Real.exp_pos t
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hr₀ : 0 < initialRadius R := by unfold initialRadius;positivity
  have hr₁ : Real.exp t ≤ initialRadius R := by unfold initialRadius;linarith only [hr]
  have hs₀ : y.S ≤ (initialRadius R)^2 :=
    ht'.le.trans (pow_le_pow_left₀ hpos.le hr₁ _)
  have he₁ : Real.sqrt (s.grid.t (l+1)) ≤ 2*initialRadius R :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hb,pow_le_pow_left₀ hpos.le hr₁ 2,sq_nonneg (initialRadius R)]⟩
  have h₁ : 1 ≤ 12*L^2 := by nlinarith only [hL]
  have h₂ : initialError a.γ R t ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg a.pos.le (by positivity)))
  have ht₀ := a.leg (h₀) hl.le ht hsmall hR hL hL' hc (by
    intro z
    change ‖((h₀).stage l).V (restore W z)‖ ≤ L/y.S
    rw [ht']
    exact hV (restore W z))
  have h₃ : H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ y.S*(L*H/Real.exp t^2) := by
    rwa [ht',mul_div_cancel₀ _ (by positivity)]
  have hw := d.early_mix (R:=R) hs hk X hl ht p Q hQ hQ' hr₀ (by unfold initialRadius;linarith only [hr'])
    (by unfold initialRadius;linarith only [hR]) hs₀ he₁ h₁
    (by unfold initialError;positivity) h₂ hH h₃ hT ht₀.1
  have he' : dist p.1 p.2 ≤ R/240 → ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ Q → z.2 ∈ Q →
        (∀ x, dist p.1 x ≤ R/240 →
          ‖y.G z.1 (markedSource y x)-y.G z.2 (markedSource y x)‖ ≤ initialError a.γ R t/y.S) ∧
        ∀ v : UnitTorusDomain, Alarm.Inside (v:H₀) p.2 (initialRadius R) →
          d.supplied X hk l z.1 (v:H₀) = d.supplied X hk l z.2 (v:H₀) := by
    intro hxy
    filter_upwards [he] with z hz h₁' h₂'
    refine ⟨fun x hx => ht₀.2 hx (fun u hu => (hz h₁' h₂' u hu).1),?_⟩
    intro v hv'
    refine (hz h₁' h₂' v ?_).2
    filter_upwards [hv'] with u hu
    intro he''
    refine hu (fun hm => he'' ?_)
    apply Metric.mem_closedBall.mpr
    have hu' := Metric.mem_closedBall.mp hm
    rw [dist_comm p.1] at hxy
    unfold initialRadius at hu'
    exact (dist_triangle u p.2 p.1).trans (by linarith only [hu',hxy,hR])
  specialize hw he'
  dsimp only at hw
  change ((h₀).contact hl.le ht).S = _ at ht'
  rwa [ht'] at hw


end Board
end Gauge
end Critical.Shield.Method.Vary
