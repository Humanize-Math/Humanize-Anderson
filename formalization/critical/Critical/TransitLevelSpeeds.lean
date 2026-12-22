import Critical.TransitJointPulse
import Critical.TransitLevelDamped
import Critical.TransitLevelViewed
import Critical.TransitJointValues
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelSpeedsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}

namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}



def LevelSpeeds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        (∀ f, RealAxis.Controlled (scale (j+1)) f → ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
          |deriv (g.levelStill w y c f) t| ≤ Real.exp (-(β/200)*scale (j+1))) ∧
        ∀ n, j ≤ n → n ≤ j+1 → ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
          |deriv (g.levelMeter w y c n) t| ≤ Real.exp (-(β*scale j)/30)/2


theorem LevelSpeeds.tests {κ : ℝ} (h : LevelSpeeds W φ m B R κ)
    (hu : β ≤ 1/100000000)
    (hs : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied) :
    LevelTests W φ m B R κ := by
  obtain ⟨ε,hε⟩ := Freeze.tolerance (show 0 < 10*q.half.δ by have := q.half.pos; positivity)
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun j => 1/Real.sqrt (scale (j+1))) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      hh.inv_tendsto_atTop.sqrt
  have ht := he.eventually (ge_mem_nhds (lt_min hε.positive
    (show 0 < (β/2)/1024 by have := q.beta; positivity)))
  have hb : β/2 ≤ 1/100000000 := by linarith only [hu]
  have ha : 10*(β/1000) ≤ Critical.Budget.tau Critical.Budget.a := by
    unfold Critical.Budget.tau Critical.Budget.a
    linarith only [hu]
  refine h.mono fun T h => h.mono fun J h D hD => ?_
  filter_upwards [h D hD,hh.eventually hs,hh.eventually (Link.sufficient D T),ht,
    hh.eventually (large_tests W φ m.half B hb)] with j hj hv hw ht hl
  intro w y hend hfast g x a c hpath
  obtain ⟨hstill,hmeter⟩ := hj hend hfast g hpath
  have hn := scale_pos (j+1)
  have hg := hl _ ⟨le_rfl,by linarith only [hn]⟩ g
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  refine ⟨⟨g.levelStill w y c,?_,?_⟩,hmeter⟩
  · intro t h
    exact g.interior_pinned (hv g) hg.charges (hpath.safe t h) (hpath.level t h) hε h₁ ha
  intro f hf
  exact ⟨hpath.still_lip hend hw h₂ hg hf,hstill f hf⟩

end Gauge
end Critical.Shield.Method.Vary
