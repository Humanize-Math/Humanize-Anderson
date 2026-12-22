import PaperAlignment.SecantFlightJoin
import PaperAlignment.CommonSegmentArc
import PaperAlignment.SecantReduction

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantVelocityIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {c : ℝ → ℝ} {E : ℝ}

theorem ZeroMassTrack.integral_secant (hc : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T) (hn : 2 ≤ N)
    (hx : p ∈ v.ReadingDomain N J R ε b) (hz : z ∈ v.ReadingDomain N J R ε b)
    (hr : ∃ C : ℝ≥0, LipschitzOnWith C (v.normalizedReadout N b) (v.ReadingDomain N J R ε b))
    (hs : v.SameCoupling N J R ε (Real.exp (-(2*(1/400))*N)))
    (hh : 2*((count N:ℝ)*(2*Real.exp (-(2*(1/400))*N)))/N ≤ Real.exp (-(1/400)*N))
    (hd : ∀ i < count N, ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
      ‖deriv (v.lineRead N b p z c (count N) i) r - secantMove N p z (count N)‖ ≤
        E * arcSize N p z (count N)) :
    v.secantError N p z b ≤
      2*E*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) + Real.exp (-(1/400)*N) := by
  let f := v.normalizedReadout N b ∘ atChord p z c
  have he := hc.into hx.2.2 hz.2.2
  have e := Chord.safe_ends hx.1 hz.1 v.pos
  have h₀ : (atChord p z c 0).2 = p.2 := by
    unfold atChord
    rw [Chord.curve_left (lt_of_lt_of_le (by have := v.pos; positivity)
      (clock_range w.region.small v.pos e.left).1) (Chord.safe_positive hx.1)]
  have h₁ : (atChord p z c 1).2 = z.2 := by
    unfold atChord
    rw [Chord.curve_right (lt_of_lt_of_le (by have := v.pos; positivity)
      (clock_range w.region.small v.pos e.right).1) (Chord.safe_positive hz.1)]
  obtain ⟨u,hu,hv,hw⟩ := replace_nodes f (GridLine.size hn (le_refl (1:ℝ))).1
    (hs b _ p (he (left_mem_Icc.mpr zero_le_one)) hx h₀)
    (hs b _ z (he (right_mem_Icc.mpr zero_le_one)) hz h₁)
  have hj := join_velocity (F:=v.lineRead N b p z c (count N)) (u:=u)
    (y:=clock z-clock p) (G:=kinetic z-kinetic p) (E:=E)
    (H:=2*Real.exp (-(2*(1/400))*N)) (GridLine.size hn (le_refl (1:ℝ))).1
    (fun _ hi => hc.regular w hx.1 hz.1 hx.2.2 hz.2.2 hr hi) hd hw
  rw [hu,hv] at hj
  unfold normalizedReadout at hj
  exact (chain_secant hn hj).trans (add_le_add le_rfl hh)

end Gauge
end Critical.Shield.Method.Vary
