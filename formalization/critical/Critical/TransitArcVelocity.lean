import Critical.TransitArcSecant
import Critical.TransitArcHarmonics
import Critical.ClockDiagonalJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

open LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

theorem harmonic_lp (k : Grid 4) (w : Input) : MemLp (p.harmonic k w) 2 ν₀ := by
  obtain ⟨C,_,hb⟩ := p.harmonic_bound k
  exact MemLp.of_bound (p.harmonic_meas k w).aestronglyMeasurable C
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb w z)

def harmonicSecant (w v : Input) (k : Grid 4) (t : ℝ) (z : ℕ → Ω) :=
  (p.harmonic k (w+t • v) z - p.harmonic k w z)/t

def harmonicFluctuation (w : Input) (z : ℕ → Ω) :=
  p.harmonic 0 w z - ∫ r, p.harmonic 0 w r ∂ν₀

theorem harmonic_variation (hw : ∀ᶠ u in 𝓝 w, s.Room u) (he : 0 < ε)
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ),
      |∫ z, p.harmonicFluctuation w z * p.harmonicSecant w v 0 t z ∂ν₀| ≤ ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      |variance (p.harmonic 0 (w+t • v)) ν₀ - variance (p.harmonic 0 w) ν₀| ≤ 3*ε*t := by
  have ht : Tendsto (fun t:ℝ => w+t • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t:ℝ => w+t • v)).tendsto 0
  obtain ⟨C,_,h₁⟩ := p.harmonic_square 0
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), (C*‖v‖^2)*t < ε :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds
      (show (C*‖v‖^2)*id 0 < ε by simpa using he))
  filter_upwards [hc,((ht.eventually hw).and hn).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hp hh hpos
  have ht₀ : 0 < t := hpos
  refine Meter.variance_velocity ht₀ (p.harmonic_lp 0 w) (p.harmonic_lp 0 _) hp ?_
  have hd := h₁ hh.1 hw.self_of_nhds
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hd
  refine hd.trans ?_
  rw [show C*(t^2*‖v‖^2) = C*‖v‖^2*t*t by ring]
  exact mul_le_mul_of_nonneg_right hh.2.le ht₀.le

end Shot
end Gauge
end Critical.Shield.Method.Vary
