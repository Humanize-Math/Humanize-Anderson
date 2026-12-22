import Critical.TransitLevelPrices
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelSignedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




def LevelSigned (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          g.LevelPrices (levelState j w y c t) (levelVelocity j w y c t)

theorem LevelSigned.speeds {κ : ℝ} (h : LevelSigned W φ m B R κ)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (crudePrice m.half + 2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N) :
    LevelSpeeds W φ m B R κ := by
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  have hb : β/2 ≤ 1/100000000 := by linarith only [hu]
  refine h.mono fun T h => (h.and_eventually (free_levels hc hcore (2*R))).mono ?_
  rintro J ⟨h,hfree⟩ D hD
  filter_upwards [h D hD,hh.eventually hfree,hh.eventually (Link.sufficient D T),
    hh.eventually (large_tests W φ m.half B hb),hh.eventually (eventually_ge_atTop (2000/β))]
    with j hj hv hw hl hn
  intro w y hend hfast g x a c hpath
  have hlarge := hl _ ⟨le_rfl,by linarith only [scale_pos (j+1)]⟩ g
  have hr := ((hj hend hfast g hpath).and (hpath.points hend hw)).mono
    (fun t ht (hi : t ∈ Ioo (0:ℝ) 1) =>
      (ht.1 hi (ht.2 hi)).derivatives (ht.2 hi)
        (hv g (hpath.safe t (Ioo_subset_Icc_self hi)) (hpath.level t (Ioo_subset_Icc_self hi)))
        hu hn hlarge)
  exact ⟨fun F hF => hr.mono fun _ h hi => (h hi).1 F hF,
    fun n ha hb => hr.mono fun _ h hi => (h hi).2 n ha hb⟩

end Gauge
end Critical.Shield.Method.Vary
