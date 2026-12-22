import Critical.AlarmBridgeLift
import Critical.AlarmHalfMesh

/-! Uniform choice of the cap and the mass width, valid also for
the upper endpoint of a dyadic comparison. There the half-rate plan
uses exactly the prescribed terminal time of the lower endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeRegionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 192000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

private theorem upper_budget (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/6)^(1/4:ℝ)*K ∧ 8*(10*(2*β))*K < 1/100 := by
  let z := (β/6)^(1/4:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z ^ 4 = β/6 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ β/6)]
    norm_num
  have hu : z ≤ 1/100 := by
    apply (pow_le_pow_iff_left₀ hz.le (by norm_num : (0:ℝ) ≤ 1/100)
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [he]
    linarith
  refine ⟨2/z,(le_div_iff₀ hz).mpr (by linarith),?_,?_⟩
  · change 1 < z * (2/z)
    rw [mul_div_cancel₀ _ hz.ne']
    norm_num
  · rw [← mul_div_assoc,div_lt_iff₀ hz]
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hu 3) hz.le
    rw [← pow_succ,he] at hl
    linarith

private theorem ridge_large (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 2*β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, ∀ᶠ N in atTop,
      ∀ s : Gauge W φ m B N, s.Ridge J R A := by
  obtain ⟨K,hK,hm,hk⟩ := upper_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 2*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨v,hv⟩ := (uniform_closed W φ m 2 (by norm_num) d hb hT).exists
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt v)+1)),
    eventually_gt_atTop (0:ℝ)] with R hR hp
  filter_upwards [large_height φ (rateAt v) q.beta R] with J hJ
  obtain ⟨e,h,hmean⟩ := hv J
  refine ⟨(rateAt v).height φ β J,?_⟩
  filter_upwards [radial_bound (by norm_num) hb d hh hK hk' hT h (hmean K hm)] with N hN
  exact fun g => ⟨hp,hJ,fun x hx => hN _ (g.at_length x) (g.valid hx) R hR⟩


private theorem price_nonneg (φ : UnitTorusMollifier) (hb : 0 < B) {R : ℝ} (hr : 0 < R) :
    0 ≤ massPrice φ B R := by
  unfold massPrice massLimit
  positivity

theorem regions (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ A A' : ℝ,
      ∀ D₀ : ℝ, ∀ᶠ j in atTop,
        (∀ s : Gauge W φ m B (scale j), s.Region J R A D₀ T) ∧
        (∀ s : Gauge W φ m.half B (scale (j+1)), s.Region J R A' D₀ T) := by
  have hh' : 103 < m.half.H := hh
  have hd' : q.half.δ ≤ 2*(β/2) := by rw [show 2*(β/2) = β by ring]; exact hδ
  filter_upwards [ridge_uniform W φ m d hh hb hδ hu hT,
    ridge_large W φ m.half d.half hh' hb hd' (by linarith only [hu,q.beta]) hT,
    eventually_gt_atTop (0:ℝ)] with R hR hR' hr
  filter_upwards [eventually_gt_atTop (massPrice φ B R*(2*Real.pi)^2)] with T ht
  filter_upwards [hR,hR',eventually_gt_atTop T] with J ⟨A,hA⟩ ⟨A',hA'⟩ hJ
  refine ⟨A,A',?_⟩
  intro D₀
  have he := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))
  have hs : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [scale_tendsto.eventually hA,hs.eventually hA',
    scale_tendsto.eventually (Link.sufficient D₀ T),hs.eventually (Link.sufficient D₀ T),
    scale_tendsto.eventually he,hs.eventually he] with j h₁ h₂ w₁ w₂ e₁ e₂
  exact ⟨fun s => ⟨h₁ s,w₁,price_nonneg φ hb hr,ht,hJ,by linarith only [hu],e₁⟩,
    fun s => ⟨h₂ s,w₂,price_nonneg φ hb hr,ht,hJ,by linarith only [hu],e₂⟩⟩

end Gauge
end Critical.Shield.Method.Vary

