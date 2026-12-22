import Critical.TransitBoardRawTests
import Critical.TransitFlatConditions

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFlatLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





def DetailedSurveyTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∀ (_ : StandardBorelSpace Ω) (_ : Nonempty Ω), ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ), ∀ K ≥ (1:ℝ),
    ∃ C ≥ (1:ℝ), ∃ L ≥ (1:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          g.FreeLevel (levelState j w y c t) →
          ∀ h : g.Room (levelInput j w y c t),
            SurveyAt h K C R L

def SurveyTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  DetailedSurveyTests W φ m B R κ ∨ RawTests W φ m B R κ

theorem DetailedSurveyTests.natural {κ : ℝ} (h : DetailedSurveyTests W φ m B R κ) :
    β ≤ 1/100000000 → NaturalTests W φ m B R κ := by
  intro hb inst hn
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  refine (h inst hn).mono fun T h => h.mono fun J h D hD => ?_
  have hb' : β/2 ≤ 1/100000000 := by linarith only [hb]
  obtain ⟨K,hK,hstart⟩ := first_stationary W φ m.half B (J/2) hb'
  obtain ⟨C,hC,L,hL,h⟩ := h D hD K hK
  refine ⟨3*C,by linarith only [hC],?_⟩
  have hp := half_pos q.beta
  have ht : ∀ᶠ n : ℝ in atTop, radiusTime (-(β/2)*n) ≤ β/2 := by
    filter_upwards [eventually_ge_atTop ((-Real.log (β/2))/(β/2))] with n hn'
    rw [radiusTime,← Real.exp_nat_mul]
    refine le_trans ?_ (Real.exp_log hp).le
    apply Real.exp_le_exp.mpr
    push_cast
    have hh := (div_le_iff₀ hp).mp hn'
    linarith only [hh,Real.log_nonpos hp.le (by linarith only [hb'] : β/2 ≤ 1)]
  have htime : ∀ᶠ n : ℝ in atTop, 1 + Real.log (8*(2+1+B+1))/2 ≤ (β/2)*n/20 := by
    filter_upwards [eventually_ge_atTop ((1+Real.log (8*(2+1+B+1))/2)*20/(β/2))] with n he
    linarith only [(div_le_iff₀ hp).mp he]
  filter_upwards [h,hh.eventually (Link.sufficient D T),hh.eventually (eventually_ge_atTop (128*D)),
    hh.eventually (eventually_ge_atTop L),hh.eventually (eventually_ge_atTop (5000:ℝ)),
    hh.eventually (eventually_ge_atTop (1600*C)),hh.eventually ht,
    hh.eventually (large_tests W φ m.half B hb'),hh.eventually hstart,hh.eventually htime]
    with j hj hw hl hn' ha hc ht' hh' hf he₀
  intro w y hend hfast g x a c hpath
  filter_upwards [hj hend hfast g hpath] with t ht hi hpt hs Y hY p h
  have hD' : D/scale (j+1) ≤ 1/128 :=
    (div_le_iff₀ (scale_pos _)).mpr (by linarith only [hl])
  have hv := stationary_gain hend hw (by linarith only [hb']) hD' hi c
  have hlarge := hh' _ ⟨le_rfl,by linarith only [ha]⟩ g
  have he : 1600*C ≤ Real.exp (5*scale (j+1)) :=
    hc.trans (by linarith only [ha,Real.add_one_le_exp (5*scale (j+1))])
  have hx := (ht hi hpt hs h).flat hpath hi hend hw hD' hlarge
    (by linarith only [hb']) ht' hpt hs hL ha he hf he₀
  exact hx.scaled (naturalSize_bound (hL.trans hn')).1 hC hL hn' hv
    (hY.imp_right stationary_time) p

theorem SurveyTests.motions [StandardBorelSpace Ω] [Nonempty Ω]
    {κ : ℝ} (h : SurveyTests W φ m B R κ) (hu : β ≤ 1/100000000)
    (hκ' : 8000000*(β/2) < 3*κ) (hκ : 0 < κ) :
    MidMotions W φ m B R κ := by
  rcases h with h | h
  · exact ((h.natural hu).blocks hκ').motions hκ
  · exact h.motions hκ' hκ

end Gauge
end Critical.Shield.Method.Vary
