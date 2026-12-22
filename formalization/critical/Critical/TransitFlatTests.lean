import Critical.TransitFlatSpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFlatTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





def FlatTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∀ (_ : StandardBorelSpace Ω) (_ : Nonempty Ω), ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ), ∃ C ≥ (1:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          g.FreeLevel (levelState j w y c t) →
          ∀ h : g.Room (levelInput j w y c t),
            FlatSurvey h C (naturalSize (j+1) w y) (levelVelocity j w y c t).2.1

theorem FlatTests.natural {κ : ℝ} (h : FlatTests W φ m B R κ) :
    NaturalTests W φ m B R κ := by
  intro inst hn
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  refine (h inst hn).mono fun T h => h.mono fun J h D hD => ?_
  obtain ⟨C,hC,h⟩ := h D hD
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hh.eventually (Link.sufficient D T),hh.eventually (eventually_ge_atTop (128*D)),
    hh.eventually (eventually_ge_atTop (1:ℝ))] with j hj hw hl hn'
  intro w y hend hfast g x a c hpath
  filter_upwards [hj hend hfast g hpath] with t ht hi hp hs Y hY p h
  have hD' : D/scale (j+1) ≤ 1/128 :=
    (div_le_iff₀ (scale_pos _)).mpr (by linarith only [hl])
  have hv := stationary_gain hend hw (by linarith only [q.short]) hD' hi c
  exact (ht hi hp hs h).natural (naturalSize_bound hn').1 hv
    (hY.imp_right stationary_time) p

end Gauge
end Critical.Shield.Method.Vary
