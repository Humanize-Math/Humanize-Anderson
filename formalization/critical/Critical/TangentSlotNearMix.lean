import Critical.TangentSlotNearApprox
import Critical.TangentSlotNearLens
import Critical.TangentSlotNearWork
import Critical.TangentSlotNearCouple
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearMixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearMixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearMixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

def transferCost (a : LensCharges q) (A c H S t Y R : ℝ) :=
  liveError A c H (a.D+a.L) a.γ a.T a.ε S ((Real.exp t)^2) +
    legCost a.hκ a.L (Real.exp t) S Y R

theorem live_mix (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (h : Regime C N θ) (hθ : 0 < θ) (hi : i ≤ endIndex) (hk : k ≤ endIndex)
    (hv : d.Scalable X H c) (hH : 0 < H)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hw : w ∈ Plate β J A) (hil : indices i ≤ l)
    (hl : l ≤ s.grid.k) {t F Y : ℝ} (ht : t ∈ s.grid.arc l)
    (hp : Alarm.Thermal.Slender t) (hk' : rad k ≤ Real.exp t)
    (hF : nearThreshold m φ M ≤ F) (hr' : Cubic.Warm.zone N F θ (radiusTime t) ≤ R)
    (a : LensCharges q) (hb : 4*(d.site hi).S ≤ (Real.exp t)^2)
    (hh : d.LiveTest hi hk X H c (Real.exp t) Y a.κ R)
    (p : Ends) (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2)
    (he : ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ d.calm (indices i) l p.1 t → z.2 ∈ d.calm (indices i) l p.1 t →
      ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) p.1) →
        s.potentialAt l w z.1 (v:H₀) = s.potentialAt l w z.2 (v:H₀)) :
    let Q := d.calm (indices i) l p.1 t
    let V := d.testedMark X hk hl ht p
    let B₀ := transferCost a A c H (d.site hi).S t Y R
    (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
    Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
      (2*B₀) := by
  intro Q V B₀
  let b := d.site hi
  let a' := (h₀).contact hl ht
  let f := cooled a' b
  let g := d.traceEntry hi hk X (f p.1) (f p.2)
  have hQ : MeasurableSet Q := d.calm_measured _ hl _ _
  have hQ' : Q ⊆ (h₀).safe (indices i) := d.calm_safe hil _ _
  have hR : 0 ≤ R := by
    have := s.pos
    have := d.fit.pos hi
    exact le_trans (by positivity) hh.diameter
  have hr₀ := Real.exp_pos t
  have ht₀ : a'.S = (Real.exp t)^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hb' : b.S ≤ a'.S := by unfold b; linarith only [ht₀,hb,(d.site hi).positive]
  have hj := s.scheduled d.fit d.small hi
  have hu : s.grid.t (indices i) ≤ (Real.exp t)^2 := by
    have hv := (s.grid.onArc hj.bound hj.arc).before
    change s.grid.t (indices i) ≤ (d.site hi).S at hv
    exact hv.trans (hb'.trans_eq ht₀)
  obtain ⟨hl₁,hl₂⟩ := a.legs (h₀) hj.bound hl hj.arc ht hp (hb.trans_eq ht₀.symm)
  have h₀' := d.live_approx hd hs hi hk hv hr hβ hil hl ht p hxy hp.1 a.hD a.hγ
    a.hL a.hκ (a.shell (h₀) hl ht hp) hl₁
    (fun {_ _} hz => a.patch (h₀) hil hl hj.arc ht hp hz hb')
  let B₁ := legCost a.hκ a.L (Real.exp t) b.S Y R
  change Capped ((ν₀).restrict Q) 128 (fun z => V z - g z)
    (liveError A c H (a.D+a.L) a.γ a.T a.ε b.S a'.S) at h₀'
  rw [ht₀] at h₀'
  have remote (hxy' : R/240 ≤ dist p.1 p.2) : Capped ((ν₀).restrict Q) 128 g B₁ :=
    (d.trace_remote hs h hi hk hv hH hh hxy' a.hκ hr₀ hp.1 a.hL
      (F:=f p.1) (G:=f p.2) (hl₁ p.1) (hl₁ p.2)).mono_measure
      (Measure.restrict_mono hQ' le_rfl)
  have h₁ := Twin.first ν₀ (OffBall.rawInfo W (testing R p.1)).le
  have h₂ := Twin.second ν₀ (OffBall.rawInfo W (testing R p.1)).le
  refine ⟨fun hxy' => joined_single hQ h₀' (remote (by linarith only [hR,hxy'])),
    joined_twins h₁ h₂ hQ h₀' ?_⟩
  rcases le_total (R/240) (dist p.1 p.2) with hf | hf
  · exact cap_on_twins h₁ h₂ hQ (remote hf)
  have tr (x : UnitTorus) (hx : dist p.1 x ≤ R/240) :
      ∀ᵐ z ∂(twins W (testing R p.1)).restrict (Q ×ˢ Q), LocalLeg
        (warm_pos b.positive) (f x z.1 - f x z.2) x (Real.exp t) a.κ
          (a.L/b.S^2 * quietRate a.κ R (Real.exp t)) := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (hQ.prod hQ)] with z hz hz'
    exact hl₂ hR hx (hz hz'.1 hz'.2)
  exact d.trace_nearby hd hs h hθ hi hk hv hH hw hk' hu hF hr' hh hf a.hκ hr₀
    hp.1 a.hL (F:=f p.1) (G:=f p.2) hQ' (hl₁ p.1) (hl₁ p.2)
      (tr _ (by rw [dist_self]; positivity)) (tr _ hf)

end Board
end Gauge
end Critical.Shield.Method.Vary
