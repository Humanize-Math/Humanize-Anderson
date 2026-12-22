import Critical.TransitArcSpanForm
import Critical.TransitArcSpanPair
import Critical.TransitArcSpanContact
import Critical.TransitArcSpanRecord

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator


local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



variable {x : State}
open Scan


open LinearFlow.Meter
variable {ξ : ℝ}


open Even.Pieces
variable [StandardBorelSpace Ω]

theorem span_samples (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B : ℝ) :
    ∃ D C c : ℝ, 1 ≤ D ∧ 0 ≤ C ∧ 0 < c ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State}, s.Room (-A,x,0) →
    ∀ {y : ℝ}, s.Shot y → -A ≤ y → y < -β*A →
    ∀ (hr : 0 < radiusTime y/512) (i₀ : UnitTorus) {R : ℝ},
    D*Real.sqrt (radiusTime y) ≤ R →
    ∀ᵐ v ∂Twin.law ν₀ (OffBall.rawInfo W (Metric.closedBall i₀ (R/4))).le,
      ∀ i, dist i i₀ ≤ R/32 →
      let a := s.gridPhase (s.grid.firstFace y) x
      ∀ z, radiusTime y*‖physicalHeatSmoothedKernel hr (reaction a (radiusTime y) (kinetic x) v.1) (i,z) -
        physicalHeatSmoothedKernel hr (reaction a (radiusTime y) (kinetic x) v.2) (i,z)‖ ≤
        C*Real.exp (-c*(R/Real.sqrt (radiusTime y))) := by
  obtain ⟨D,H,c,hD,hH,hc,h₁⟩ := span_forms W φ m hprof B
  have hb : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,b,hC,hb',h₂⟩ := Contact.span_pair (Ω:=ℕ → Ω) q.beta hb hH hc
  refine ⟨D,C,b/2,hD,hC,by positivity,?_⟩
  filter_upwards [h₁,small_sections q.setup.beta] with A hN hn
  intro s x h y p hstart hy hr i₀ R hR
  let a := h.contact p.bound p.arc
  let r := Real.sqrt (radiusTime y)
  have he : time (-y) = radiusTime y := by rw [time,neg_neg]; rfl
  have hs : a.S = r^2 := he.trans (Real.sq_sqrt (Mass.pos y).le).symm
  have hw : 0 < r := Real.sqrt_pos.mpr (Mass.pos y)
  have hε : h.data.i.ε^2 ≤ time (-y) := by
    have hu : h.data.i.ε = Real.exp (- - -A) := record_scale h.pos x
    rw [hu,neg_neg,time,neg_neg]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hstart) _
  have hfit := hN h (span_strict p hy) p.arc hε i₀ (by rw [he]; exact hR : D*Real.sqrt (time (-y)) ≤ R)
  have h₀ := hn _ (s.grid.onArc p.bound p.arc).short
  change Real.sqrt (time (-y)) ≤ 1 ∧ 2*Real.pi*Real.sqrt (time (-y)) ≤ 1 at h₀
  rw [he] at h₀ hfit
  have hprep (z : ℕ → Ω) : Decay.Prepared (a.b.V z) r heatCost :=
    fun {_ _} hψ hk => h.prior_prepared p.bound p.arc hw hs z hψ hk
  have hp := h₂ hw h₀.1 h₀.2 (Real.sq_sqrt (Mass.pos y).le) hr h.cube a rfl hs (h.kinetic_stage _)
    (p.mode_frame h).1 (p.span_reaction h)
  have hpos : 0 ≤ R := (mul_pos (zero_lt_one.trans_le hD) hw).le.trans hR
  have hg (z : ℕ → Ω) : reaction (s.gridPhase (s.grid.firstFace y) x) (radiusTime y)
      (kinetic x) z = a.G z := by
    rw [h.gridPhase_eq]
    exact p.span_reaction h z
  filter_upwards [hfit] with v hv i hi _ z
  rw [hg,hg]
  have h₃ := hp v.1 v.2 (hprep _) (hprep _) (div_nonneg hpos (by norm_num) : 0 ≤ R/2) (hv i hi) z
  dsimp only [r] at h₃
  rw [Real.sq_sqrt (Mass.pos y).le] at h₃
  rw [show -(b/2)*(R/Real.sqrt (radiusTime y)) = -b*(R/2/Real.sqrt (radiusTime y)) by ring]
  exact h₃

end Room
end Gauge
end Critical.Shield.Method.Vary
