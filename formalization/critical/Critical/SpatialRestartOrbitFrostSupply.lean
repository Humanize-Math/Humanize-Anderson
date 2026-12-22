import Critical.TangentDuoWide
import Critical.SpatialRestartOrbitNet
import Critical.SpatialRestartOrbitFrostScale
import Critical.SpatialRestartOrbitAdaptiveWindows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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

variable {h : s.Room w} {D₀ : ℝ}


namespace FlatBoard

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room


variable {H t d ε : ℝ} {v : Input} {i : ℕ}

open Tangent.Even.Pieces


theorem response_frost (k : ℕ) (X : Column) (hl : l < s.grid.k)
    (hw : Room.RawWindow s) (ha : annularGain A 128 ≤ Real.exp (13*A))
    (a : ℝ) (hh : |a| ≤ σ) (h₁ : |a| ≤ 1) :
    let U := ((b.terminalMotion k X).scaled (-a) (by rwa [abs_neg])).response l
    Capped (ν₀) 256 U (Real.exp ((2*historyExponent m+60)*A)*σ) ∧
      ∀ᵐ z ∂ν₀, Reach s l (U z) := by
  let d := b.terminalMotion k X
  let U := (d.scaled (-a) (by rwa [abs_neg])).response l
  have hs := (abs_nonneg _).trans hh
  have hr : ∀ᵐ z ∂ν₀, ‖U z‖ ≤ σ*‖d.response l z‖ := by
    refine .of_forall fun z => ?_
    change ‖(d.scaled (-a) _).response l z‖ ≤ _
    rw [d.scaled_response, _root_.norm_smul ((-a:ℝ):ℂ) (d.response l z),Complex.norm_real,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  constructor
  · have hg := hw.2 h₀ (last) l hl.le
    refine ((b.terminal_response_256 k X hl.le hg ha).weighted hs hr).mono ?_
    rw [mul_comm σ]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [historyExponent_nonneg m]) s.pos.le)) hs
  · filter_upwards [h₀.reach_noise (coord ((last)+1)) hl] with z hz
    exact hz _


variable {D' a : ℝ} {b}
open Shot.Backheat Shot.Thermal
local notation "i₀" => s.grid.firstFace t

def FrostLong (b : FlatBoard h₀ θ D₀) (k : ℕ) (X : Column) (v : Input)
    (a H D' : ℝ) (r : s.Shot t) : Prop :=
  ∀ p : Ends, ∀ R : ℝ, D'*A*Real.exp t ≤ R →
    let S := h₀.safe (i₀)
    let V := h₀.frostLive r.bound r.arc v ((b.terminalMotion k X).response (i₀)) a p
    Capped ((twins W (testing R p.1)).restrict (S ×ˢ S)) 4
      (fun z => V z.1 - V z.2) (Real.exp (-320*A)*H/4)

theorem EarlierSize.frost_long (hb : b.EarlierSize k X v a H (2*historyExponent m+60))
    (hd : DecisionJets W φ m B) (r : s.Shot t)
    (hl : (i₀) < s.grid.k) (hh : (level) k ≤ (i₀)) (hH : 0 ≤ H)
    (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A)
    (hscale : h₀.FrostRingScale hl.le r.arc
      ((open_frost_focus q).choose * frostRatio m) (frostRatio m))
    (hD : 163850*frostRatio m ≤ D') :
    b.FrostLong k X v a H D' r := by
  obtain ⟨hL,hdep,hγ⟩ := frostRatio_ge m
  have htj := hb.2 (i₀) hl.le
  rw [←mul_assoc] at htj
  intro p R hr
  apply b.frost_linear hd k X (neg_neg A).ge hl hh hφ hm r.arc hscale hL hdep hγ
    hH hb.1 htj p
  intro _
  have hA := s.pos
  refine le_trans ?_ hr
  rw [←mul_assoc, ←mul_assoc]
  gcongr


variable (b) {ξ ρ : ℝ}

theorem frost_idle (k : ℕ) (X : Column) (r : s.Shot t) (hN : 0 ≤ N) (hH : 0 ≤ H) :
    b.FrostSafe k X 0 0 N H ξ ρ D' r ∧ b.FrostLong k X 0 0 H D' r := by
  let U := (b.terminalMotion k X).response (i₀)
  have he (p : Ends) (z : ℕ → Ω) : h₀.frostLive r.bound r.arc 0 U 0 p z = 0 := by
    have hi₀ : Shot.insertion (h₀.contact r.bound r.arc) z 0 = 0 := by
      ext1 f
      change kineticJet (0:State) (Shot.lift (h₀.contact r.bound r.arc) z f) = 0
      have hh := kineticJet_bound (0:State) (Shot.lift (h₀.contact r.bound r.arc) z f)
      have hv : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    simp [Room.frostLive,Shot.markedLeg,Room.correctedJet,hi₀]
  have zero {α : Type} [MeasurableSpace α] {μ : Measure α}
      {V : α → ℂ} {B : ℝ} (hb : 0 ≤ B) (hz : ∀ z, V z = 0) : Capped μ 4 V B := by
    rw [show V = 0 from funext hz]
    exact (Bound.zero.mono hb).capped
  have ha := s.pos
  have ht := Alarm.Mass.pos t
  constructor
  · unfold FrostSafe
    intro l S Y p hp V
    refine ⟨zero (by positivity) (he p),?_⟩
    intro R hr
    have hy : 0 ≤ frostBand A Y ρ R t := by unfold Y frostBand;positivity
    refine ⟨fun _ => zero (by positivity) (he p),fun _ => zero (by positivity) ?_⟩
    exact fun z => sub_eq_zero.mpr ((he p z.1).trans (he p z.2).symm)
  intro p R hr S V
  exact zero (by positivity) fun z => sub_eq_zero.mpr ((he p z.1).trans (he p z.2).symm)

end FlatBoard


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.SpanBundle.meas
variable {Γ I : Type} [MeasurableSpace Γ] {n : ℕ} {x : State}
local notation "i₀" => s.grid.firstFace y
local notation "U₀" => s.gridPhase (i₀) x
local notation "S₀" => radiusTime y

theorem Room.frost_charge (h : s.Room (-A,x,0)) (r : s.Shot y)
    (hw : Room.RawWindow s) (h₁ : Trajectory.Body.Inside A x)
    (hx : ‖kinetic x‖ ≤ β/1024) (d : h.RawMotion n Γ I) (hn : (i₀) ≤ n)
    {Q : (ℕ → Ω) → UnitTorusOperator} (q₀ : Meter.KernelReader W Q)
    (a : Coordinates.Kinetic) :
    let T := Meter.moved (U₀) (S₀) a Q (kinetic x)
    let Y := T + Shot.MotionData.charge (U:=d.response (i₀))
      (Meter.reaction (U₀) (S₀) (kinetic x))
    StronglyMeasurable Y ∧
      Y = T + Shot.MotionData.charge (U:=d.response (i₀)) (h.contact r.bound r.arc).G := by
  intro T Y
  have hg := (r.gap_prefix s h₁ hx hx).origin
  have heq : RealAxis.HeatSymbol.time (-y) = (S₀) := by
    rw [RealAxis.HeatSymbol.time,neg_neg];rfl
  rw [heq] at hg
  have hc := h.kernelReader r.bound hg
  have hco := hw.2 h n (i₀) r.bound
  obtain ⟨c,he,⟨read⟩,hstrong⟩ :=
    d.earlier_reads hw.1 hn r.bound hco (h.phase_potential (i₀))
  obtain ⟨reader⟩ := read.actual_reader hstrong hc hg.compact (fun z => (hg.solve z).2)
  rw [he] at reader
  refine ⟨((q₀.move hc hg a).sum reader).strong,?_⟩
  have he : Meter.reaction (U₀) (S₀) (kinetic x) = (h.contact r.bound r.arc).G := by
    funext z
    rw [h.gridPhase_eq]
    exact r.span_reaction h z
  unfold Y
  rw [he]

end Gauge
end Critical.Shield.Method.Vary
