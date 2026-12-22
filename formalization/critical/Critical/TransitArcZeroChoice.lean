import Critical.TransitArcRaiseZero
import Critical.FastFluxMoments

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSensorZeroInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Region.crossing (r : g.Region J R H D T) (hb : β' ≤ β)
    (hx : Trajectory.Body.Safe β' J' N x) :
    ∃ c ∈ Icc (low N T) (high N T), MeanPath.Interior (g.sample (c,x.2)) P R 0 := by
  let f := fun t : ℝ × ℝ => (t.2,x.2)
  have hc : ContinuousOn f (Rect (low N T) (high N T)) :=
    (continuous_snd.prodMk continuous_const).continuousOn
  have hs : ∀ t ∈ Rect (low N T) (high N T), Trajectory.Body.Safe β J N (f t) :=
    fun t ht => r.safe_mass hb hx ht.2
  have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hp := width_pos r.positive g.pos
  have hv := Link.wide hx.strength g.pos r.price r.wide
  have hl : R < 1 * g.stopped R H (low N T,x.2) := by
    refine r.ridge.large_edge hc hs r.large (z:=(0,low N T))
      ⟨h₀,left_mem_Icc.mpr r.order⟩ abs_one ?_ ?_
    · change 1 * (-(1-Link.width T N-1)) = |1-Link.width T N-1|
      rw [abs_of_nonpos (by linarith only [hp])]
      ring
    exact hv.trans_eq (show Link.width T N = |1-Link.width T N-1| by
      rw [abs_of_nonpos (by linarith only [hp])]
      ring)
  have hr : R < -1 * g.stopped R H (high N T,x.2) := by
    refine r.ridge.large_edge hc hs r.large (z:=(0,high N T))
      ⟨h₀,right_mem_Icc.mpr r.order⟩ (by norm_num : |(-1:ℝ)| = 1) ?_ ?_
    · change -1 * (-(1+Link.width T N-1)) = |1+Link.width T N-1|
      rw [abs_of_nonneg (by linarith only [hp])]
      ring
    exact hv.trans_eq (show Link.width T N = |1+Link.width T N-1| by
      rw [abs_of_nonneg (by linarith only [hp])]
      ring)
  have he := r.ridge.stopped_cont (f:=fun t => (t,x.2))
    (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => r.safe_mass hb hx ht)
  obtain ⟨c,hc',hz⟩ := intermediate_value_Icc' r.order he
    (show (0:ℝ) ∈ Icc (g.stopped R H (high N T,x.2)) (g.stopped R H (low N T,x.2)) from
      ⟨by linarith only [hr,r.ridge.positive],by linarith only [hl,r.ridge.positive]⟩)
  have hx' := r.safe_mass hb hx hc'
  have hz' : reading (g.sample (c,x.2)) P R H = 0 := hz
  have hh := retained (g.valid hx') r.ridge.positive r.ridge.gap (r.ridge.radial _ hx')
    (by rw [hz',abs_zero]; exact r.ridge.positive.le)
  rw [hz'] at hh
  exact ⟨c,hc',hh⟩

theorem Region.zero_input (r : g.Region J R H D T) (hb : β' ≤ β)
    (hx : Trajectory.Body.Safe β' J' N x) (ha : 5*R ≤ A) (hh : A ≤ H) :
    Trajectory.Body.Safe β J N (g.zeroInput R T A x) ∧
      MeanPath.Interior (g.sample (g.zeroInput R T A x)) P R 0 := by
  obtain ⟨c,hc,hi⟩ := r.crossing hb hx
  have he : ∃ t ∈ Icc (low N T) (high N T), g.stopped R A (t,x.2) = 0 :=
    ⟨c,hc,read_zero hi r.ridge.positive ha⟩
  have hz := Classical.epsilon_spec he
  have hs : Trajectory.Body.Safe β J N (g.zeroInput R T A x) := r.safe_mass hb hx hz.1
  have hu := raise_zero (g.valid hs) r.ridge.positive ha hh hz.2
  have hr := retained (g.valid hs) r.ridge.positive r.ridge.gap (r.ridge.radial _ hs)
    (by rw [hu,abs_zero]; exact r.ridge.positive.le)
  rw [hu] at hr
  exact ⟨hs,hr⟩

end Gauge
end Critical.Shield.Method.Vary
