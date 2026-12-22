import Critical.TransitArcZeroChoice
import Critical.TransitArcOverlap
import Critical.MeterHalfCoverage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLowerUpperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

variable {H T D : ℝ} {a : Course (Space Ω) m}
namespace Gauge
open Trajectory.Body.Link


variable {x : State} {g : Gauge W φ m B N} {β' J' : ℝ}


open Alarm.Selection
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def SensorSafe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R T A J N : ℝ) : Prop :=
  ∀ (g : Gauge W φ m B N) {β' J' : ℝ} {x : State},
    β' ≤ β → Trajectory.Body.Safe β' J' N x →
      Trajectory.Body.Safe β J N (g.zeroInput R T A x) ∧
        MeanPath.Interior (g.sample (g.zeroInput R T A x)) P R 0 ∧
        ∀ k, MemLp (Batch.sensorModes g R T A x k) 2 ν₀

theorem sensor_safe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hu : β ≤ 1) (hT : TalentiSharpSobolev4)
    (hK : 1 ≤ K) (hm : 1 < (β/6)^(1/4:ℝ)*K)
    (hk : 8*(10*q.setup.δ)*K < 1/100) :
    ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ A : ℝ, 5*R ≤ A →
      ∀ᶠ J in atTop, ∀ᶠ N in atTop, SensorSafe W φ m B R T A J N := by
  obtain ⟨l,hl⟩ := (uniform_closed W φ m 2 (by norm_num) d hb hT).exists
  have he : Tendsto (fun u : ℝ => 1/Real.sqrt u) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_gt_atTop (0:ℝ)] with R hR hr
  filter_upwards [eventually_gt_atTop (massPrice φ B R*(2*Real.pi)^2)] with T ht A ha
  filter_upwards [large_height φ (rateAt l) q.beta A,eventually_gt_atTop T] with J hJ hj
  obtain ⟨e,h,hmean⟩ := hl J
  filter_upwards [radial_bound (by norm_num) hb d hh hK hk hT h (hmean K hm),
    Link.sufficient 1 T,Real.tendsto_exp_atTop.eventually
      (eventually_gt_atTop (2*(φ.radius+3))),
    he.eventually (ge_mem_nhds (show (0:ℝ) < β/1024 by have := q.beta; positivity))]
    with N hn hw hv hs g β' J' x hβ hx
  let H := (rateAt l).height φ β J
  have ha' : A ≤ H := by unfold H; linarith only [ha,hJ,hr]
  have hd : g.Ridge J R H := ⟨hr,by linarith only [ha,ha',hr],
    fun y hy => hn _ (g.at_length y) (g.valid hy) R hR⟩
  have hreg : g.Region J R H 1 T := ⟨hd,hw,by unfold massPrice massLimit; positivity,ht,hj,hu,hv⟩
  obtain ⟨hx',hi⟩ := hreg.zero_input hβ hx ha ha'
  refine ⟨hx',hi,fun k => ?_⟩
  have hg := g.gap_end hx'.toInside (hx'.small.trans hs)
    (show ‖(0:Coordinates.Kinetic)‖ ≤ β/1024 by rw [norm_zero]; have := q.beta; positivity)
  exact hg.origin.ordinary_mem k

end Gauge
end Critical.Shield.Method.Vary
