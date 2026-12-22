import Critical.RingsTypical
import Critical.AlarmBridgeField

/-! The derivative in the mass direction at any admissible mass is
controlled by the ordinary single-record estimates. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ringsResponseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem count_tested (ha : 5*R ≤ rates.height φ β J) (hx : Trajectory.Body.Safe β J N x)
    (hi : Interior (s.sample x) P R u) :
    ActiveDomain W φ q m 2 B J rates (s.sample x) := by
  exact ⟨s.valid hx,fun i h t ht => (hi.bound _ h.le t ht).trans_le
    (mul_le_mul_of_nonneg_right ha (s.sample x).i.variance_pos.le)⟩

def CountTested (J R : ℝ) (rates : Contact.Rates) :=
  ∀ {x : State} (hx : Trajectory.Body.Safe β J N x) {c : ℝ},
    Trajectory.Body.Safe β J N (c,x.2) →
    Interior (s.sample (c,x.2)) P R (terminalValue (s.sample (c,x.2)) P) →
    let b := s.massRay hx
    b.verified c ∧ ActiveDomain W φ q m 2 B J rates (b.courseAt c)

theorem tested_counts (h : Reset.Control W φ m B J (rates.height φ β J))
    (ha : 5*R ≤ rates.height φ β J) :
    ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.CountTested J R rates := by
  filter_upwards [final_fourth h ha] with N he
  intro s x hx c hc hi b
  have hh := he s hx hc hi
  have ht := s.count_tested ha hc hi
  have hw := hi.trusted
  rw [s.on_ray hx hc.mass] at ht hw
  exact ⟨⟨hc.mass,hw,hh⟩,ht⟩

theorem response_crossing (norms : Collar.normalized m) (hb : 0 < B)
    (hd : SurveyBounds W φ m (2+1) B (ActiveDomain W φ q m 2 B J rates) (|m.badRate|+12))
    (hc : Reset.Control W φ m B J (rates.height φ β J))
    (ha : 5*R ≤ rates.height φ β J) :
    ∀ᶠ N in atTop, ∀ (s : Gauge W φ m B N), 
      ∀ {x : State} (hx : Trajectory.Body.Safe β J N x) {c : ℝ},
      (∀ᶠ v in 𝓝 c, Trajectory.Body.Safe β J N (v,x.2) ∧
        Interior (s.sample (v,x.2)) P R (terminalValue (s.sample (v,x.2)) P)) →
      s.feedback norms x hx c := by
  obtain ⟨p,hp,hr⟩ := MassRay.rows_of_bounds norms hd hb
  filter_upwards [tested_counts hc ha,hr,MassRay.prepared W φ m B hp] with N he hj hw
  intro s x hx c hh
  have ht := he s (x := x)
  obtain ⟨h₁,h₂⟩ := ht hx hh.self_of_nhds.1 hh.self_of_nhds.2
  apply hw (s.massRay hx) (s.margin hx) h₁ _ norms
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with v hv
  obtain ⟨h₄,h₅⟩ := ht hx hv.1 hv.2
  exact ⟨h₄,hj (s.massRay hx) h₁ h₄ h₂ h₅⟩

private theorem response_budget (hp : 0 < β) (hb : β ≤ 1/100000000) :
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

theorem response (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m)
    (norms : Collar.normalized m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 2*β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, 5*R ≤ A ∧ ∀ᶠ N in atTop,
      ∀ s : Gauge W φ m B N, s.Ridge J R A ∧ s.Responds norms J R := by
  obtain ⟨K,hK,hm,hk⟩ := response_budget q.beta hu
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
  refine ⟨_,ha,?_⟩
  filter_upwards [radial_bound (by norm_num) hb d hh hK hk' hT h (hmean K hm),
    response_crossing norms hb hd hs ha] with N hN he
  exact fun g => ⟨⟨hp,by linarith only [ha,hp],
    fun x hx => hN _ (g.at_length x) (g.valid hx) R hR⟩,he g⟩

end Gauge
end Critical.Shield.Method.Vary



