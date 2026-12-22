import Critical.AlarmBridgePass
import Critical.AlarmBridgeRegion
import Critical.SpatialKernelGauge

/-! A common radial estimate, off-ball estimates and the physical
profile suffice on the mass strip. All estimates are needed only
at a mass which reaches the terminal face. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 255000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link OffBall

variable {R A D₀ T : ℝ} {a : Course (Space Ω) m}
   {rates : Contact.Rates} {f : ℕ} {p z : Record.Box} {v : Gauge W φ m B (scale j)}

def Responds (norms : Collar.normalized m) (J R : ℝ) :=
  ∀ {x : State} (hx : Trajectory.Body.Safe β J N x) {c : ℝ},
    (∀ᶠ u in 𝓝 c, Trajectory.Body.Safe β J N (u,x.2) ∧
      Interior (s.sample (u,x.2)) P R (terminalValue (s.sample (u,x.2)) P)) →
    s.feedback norms x hx c

theorem Region.filtered (w : v.Region J R A D₀ T) (a : Ends β D₀ j p z)
    (ha : 5*R ≤ A) {norms : Collar.normalized m} (hr : v.Responds norms J R) :
    v.Filtered norms J R T p z := by
  let g := curve j p z
  let l := low (scale j) T
  let r := high (scale j) T
  have hs : ∀ x ∈ Rect l r, Trajectory.Body.Safe β J (scale j) (g x) :=
    a.safe w.range w.small w.positive w.inside
  have hc := a.continuous w.small (Rect l r) (fun _ hz => hz.1)
  intro t ht
  apply Filter.Eventually.of_forall
  intro c hi he hu hx
  refine hr hx ?_
  filter_upwards [w.ridge.nearby ha hc hs ht hi he hu] with u hu'
  exact ⟨hs (t,u) ⟨ht,Ioo_subset_Icc_self hu'.1⟩,hu'.2⟩

private theorem twin_budget (hp : 0 < β) (hb : β ≤ 1/100000000) :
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

theorem response_region (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (norms : Collar.normalized m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 2*β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, 5*R ≤ A ∧ ∀ f : ℕ, ∀ᶠ N in atTop,
      ∀ s : Gauge W φ m B N, s.Ridge J R A ∧ (s.Fallback J R f → s.Responds norms J R) := by
  obtain ⟨K,hK,hm,hk⟩ := twin_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 2*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨u,hv⟩ := (uniform_closed W φ m 2 (by norm_num) d hb hT).exists
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt u)+1)),
    eventually_gt_atTop (0:ℝ)] with R hR hp
  filter_upwards [large_height φ (rateAt u) q.beta (2*R)] with J hJ
  obtain ⟨e,h,hmean⟩ := hv J
  have hs := (Spatial.scarcity h (by norm_num) hb d hc hT hh hK hk' hm).scarce.physical
  have hd := h.off_scope (by norm_num) hb d (by positivity) hc' hT hh hK hk' hm
  have ha : 5*R ≤ (rateAt u).height φ β J := by linarith only [hp,hJ]
  refine ⟨_,ha,fun f => ?_⟩
  filter_upwards [radial_bound (by norm_num) hb d hh hK hk' hT h (hmean K hm),
    crossing norms hb hd hs ha f] with N hN he
  exact fun g => ⟨⟨hp,by linarith only [ha,hp],
    fun x hx => hN _ (g.at_length x) (g.valid hx) R hR⟩,he g⟩

end Gauge
end Critical.Shield.Method.Vary

