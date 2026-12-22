import Critical.TransitArcMassPath
import Critical.TransitFlatBoardTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcMassSurveyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





variable {C κ : ℝ}

theorem RawTests.short [StandardBorelSpace Ω] [Nonempty Ω]
    (h : RawTests W φ m B V κ)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N)
    (hR : 0 < R) (hv : 2*R ≤ V) (ht₀ : 0 < T) (D : ℝ) (hD : 0 < D) :
    ∃ U ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ (g : Gauge W φ m.half B (scale (j+1))),
      g.ShortMass D R T κ U := by
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  obtain ⟨T',hT,hT'⟩ := ((h inferInstance inferInstance).and_eventually
    (eventually_ge_atTop T)).exists
  obtain ⟨J,h,hfree,hJ⟩ := (hT.and_eventually ((free_levels hclip hcore (2*V)).and
    (eventually_gt_atTop T'))).exists
  obtain ⟨L,hL,h⟩ := h D hD
  refine ⟨L,zero_le_one.trans hL,?_⟩
  filter_upwards [h,hh.eventually hfree,hh.eventually (Link.sufficient D T')]
    with j hj hfree' hw
  intro g w y hend hfast c hlip hinside
  have hpath := short_mass_path hR hv ht₀ hT' hJ hend hw hlip hinside
  refine mass_ends (massWeight_pos (scale_pos _)) hlip ?_
  filter_upwards [hj hend hfast g hpath,hpath.points hend hw] with t ht hp' hi
  have hpt := hp' hi
  have hs := hfree' g (hpath.safe t (Ioo_subset_Icc_self hi))
    (hpath.level t (Ioo_subset_Icc_self hi))
  exact (ht hi hpt hs).2.1

theorem SurveyTests.short [StandardBorelSpace Ω] [Nonempty Ω]
    (h : SurveyTests W φ m B V κ) (hb : β ≤ 1/100000000)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N)
    (hR : 0 < R) (hv : 2*R ≤ V) (ht₀ : 0 < T) (D : ℝ) (hD : 0 < D) :
    ∃ U ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ (g : Gauge W φ m.half B (scale (j+1))),
      g.ShortMass D R T κ U := by
  rcases h with h | h
  case inr => exact h.short hclip hcore hR hv ht₀ D hD
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  obtain ⟨T',hT,hT'⟩ := ((h inferInstance inferInstance).and_eventually
    (eventually_ge_atTop T)).exists
  obtain ⟨J,h,hfree,hJ⟩ := (hT.and_eventually ((free_levels hclip hcore (2*V)).and
    (eventually_gt_atTop T'))).exists
  have hb' : β/2 ≤ 1/100000000 := by linarith only [hb]
  obtain ⟨K,hK,hstart⟩ := first_stationary W φ m.half B (J/2) hb'
  obtain ⟨C,hC,L,hL,h⟩ := h D hD K hK
  have hc' := zero_lt_one.trans_le hC
  have hl' := zero_lt_one.trans_le hL
  refine ⟨4*(2*C+1)*1601*L,by positivity,?_⟩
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
  filter_upwards [h,hh.eventually hfree,hh.eventually (Link.sufficient D T'),hh.eventually (eventually_ge_atTop (128*D)),
    hh.eventually (eventually_ge_atTop L),hh.eventually (eventually_ge_atTop (5000:ℝ)),
    hh.eventually (eventually_ge_atTop (1600*C)),hh.eventually ht,
    hh.eventually (large_tests W φ m.half B hb'),hh.eventually hstart,hh.eventually htime]
    with j hj hfree' hw hl hn' ha hc ht' hh' hf he₀
  intro g w y hend hfast c hlip hinside
  have hpath := short_mass_path hR hv ht₀ hT' hJ hend hw hlip hinside
  refine mass_ends (massWeight_pos (scale_pos _)) hlip ?_
  filter_upwards [hj hend hfast g hpath,hpath.points hend hw] with t ht hp' hi
  have hpt := hp' hi
  have hs := hfree' g (hpath.safe t (Ioo_subset_Icc_self hi))
    (hpath.level t (Ioo_subset_Icc_self hi))
  have h := hs.around.self_of_nhds
  have hD' : D/scale (j+1) ≤ 1/128 :=
    (div_le_iff₀ (scale_pos _)).mpr (by linarith only [hl])
  have hlarge := hh' _ ⟨le_rfl,by linarith only [ha]⟩ g
  have he : 1600*C ≤ Real.exp (5*scale (j+1)) :=
    hc.trans (by linarith only [ha,Real.add_one_le_exp (5*scale (j+1))])
  exact (ht hi hpt hs h).mass_charge hpath hi hend hw hD' hlarge
    (by linarith only [hb']) ht' hpt hs hL ha he hf he₀

end Gauge
end Critical.Shield.Method.Vary
