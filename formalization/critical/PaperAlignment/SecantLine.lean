import Critical.FastWaveLine
import PaperAlignment.SecantFrame

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantLineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

def secantPath (p z : State) (c : ℝ → ℝ) (k i : ℕ) (u : ℝ) : State :=
  atChord p z c (segmentAt k i u)

def secantSlope (p z : State) (k i : ℕ) :=
  deriv (fun u => Chord.couplingAt p z (segmentAt k i u))

theorem ZeroMassTrack.secant_line (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z) (hi : i < k) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      v.Line (secantPath p z c k i) r (secantSlope p z k i r) := by
  let f := secantPath p z c k i
  have e := Chord.safe_ends hx hz v.pos
  have h₀ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : Inside L (f u) :=
    (h.2 _ (segment_mem hi hu)).2.1.toInside
  obtain ⟨D,hD⟩ := h.1
  obtain ⟨E,hE,h'⟩ := e.joint_lip w.region.range w.region.small
  have hf : LipschitzOnWith ⟨E,hE⟩ (fun u => (f u).2.1) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu r hr => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (h' _ (segment_mem hi hu) _ (segment_mem hi hr) 0).1.trans
      (mul_le_mul_of_nonneg_left (segment_lip (Nat.zero_lt_of_lt hi) _ _ _) hE)
  have hg : LipschitzWith D (fun u => (f u).1) := by
    refine LipschitzWith.of_dist_le_mul fun u r => ?_
    have hl := hD.dist_le_mul (segmentAt k i u) (segmentAt k i r)
    rw [Real.dist_eq,Real.dist_eq] at hl ⊢
    exact hl.trans (mul_le_mul_of_nonneg_left (segment_lip (Nat.zero_lt_of_lt hi) _ _ _) D.2)
  filter_upwards [hg.ae_differentiableAt_real,v.clamp_regularity h₀ ⟨_,hf⟩] with r hr hs hu
  refine ⟨h₀,⟨_,hf⟩,?_,hr,hs hu⟩
  have hh := (e.coupling_smooth w.region.range w.region.small
    (segment_mem hi (Ioo_subset_Icc_self hu))).1
  have hh' : DifferentiableAt ℝ (fun s => Chord.couplingAt p z (segmentAt k i s)) r :=
    (hh.differentiableAt le_rfl).comp r (segment_derivative k i r).differentiableAt
  exact hh'.hasDerivAt


end Gauge
end Critical.Shield.Method.Vary
