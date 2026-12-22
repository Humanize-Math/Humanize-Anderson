import Critical.TransitMidPrices
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidSignedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




def MidSigned (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          g.MidPrices (Seed.View.midway (β/2) (scale (j+1))) (levelState j w y c t) (levelVelocity j w y c t)

theorem MidSigned.tests {κ : ℝ} (h : MidSigned W φ m B R κ)
    (hu : β ≤ 1/100000000)
    (hs : ∀ᶠ N in atTop, ∀ v : Gauge W φ m.half B N, v.Supplied)
    (hc : OffBall.Clipping W φ (crudePrice m.half + 2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N) :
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
  refine h.mono fun T h => (h.and_eventually (free_levels hc hcore (2*R))).mono ?_
  rintro J ⟨h,hfree⟩ D hD
  filter_upwards [h D hD,hh.eventually hfree,hh.eventually (Link.sufficient D T),
    ht,hh.eventually hs,hh.eventually (midway_setup W φ m.half B hb),hh.eventually (eventually_ge_atTop (2000/β))]
    with j hj hv hw ht hs hl hn
  intro w y hend hfast g x a c hpath
  have hlarge := hl g
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  have hr := ((hj hend hfast g hpath).and (hpath.points hend hw)).mono
    (fun t ht (hi : t ∈ Ioo (0:ℝ) 1) =>
      (ht.1 hi (ht.2 hi)).derivatives (ht.2 hi)
        (hv g (hpath.safe t (Ioo_subset_Icc_self hi)) (hpath.level t (Ioo_subset_Icc_self hi)))
        hn hlarge)
  refine ⟨⟨g.levelMid w y (Seed.View.midway (β/2) (scale (j+1))) c,?_,?_⟩,
    fun n ha hb => hr.mono fun _ h hi => (h hi).2 n ha hb⟩
  · intro t h
    have ha := g.interior_mid (hs g) hlarge (hpath.safe t h) (hpath.level t h) hε h₁
    rw [show 2*(β/2)/1000 = β/1000 by ring] at ha
    exact ha
  intro F hF
  exact ⟨hpath.mid_lip hend hw h₂ hlarge hF,hr.mono fun _ h hi => (h hi).1 F hF⟩

end Gauge
end Critical.Shield.Method.Vary
