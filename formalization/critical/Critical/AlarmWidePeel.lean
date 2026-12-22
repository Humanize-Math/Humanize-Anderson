import Critical.AlarmWideRecord
import Critical.JointPeelControl

/-! Transfer from the shorter heat window on a physical trajectory
to an ordinary scan without resetting the length at the last layer. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmWidePeelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

namespace SurveyRange

private theorem shift_time {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → UnitTorusOperator} {t s w N z₀ z₁ K c : ℝ} {hs : 0 < s} {ht : 0 < t}
    (h : s = t) (hp : SmallPoints μ V hs w N z₀ z₁ K c) :
    SmallPoints μ V ht w N z₀ z₁ K c := by subst t; exact hp

theorem points (h : SurveyRange W φ m L B J scope rates e) :
    ∃ e' : TailRange, e'.z ≤ 1 ∧ ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope),
      Tendsto (length v) atTop atTop → (∀ n, (v n).Trusted) →
      Scan.PointEstimates v e'.f e'.z e'.c := by
  obtain ⟨A,b,hA,hb,h₀⟩ := Scan.kernel_cost q (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨D,d,hD,hd,h₁⟩ := Scan.kernel_cost q (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE e.strength e.rate
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨F,c,hF,hc,hc'⟩ := double_window hA hb e.strength hz (half_pos e.rate)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨⟨F,min e.z 1,c,hF,hz,hc⟩,min_le_right _ _,?_⟩
  intro v hl ha K' _
  filter_upwards [h.survey hl ha K hK,hl.eventually hg,hl.eventually_ge_atTop (2*N₀),
    hl.eventually_ge_atTop 1] with n hh hn hlen hN
  intro j hj x hx
  let r := full (v n)
  have ho := h.origin _ (v n).allowed
  have hN' : N₀ ≤ (v n).p.N := by
    change 2*N₀ ≤ (v n).p.i.length at hlen
    linarith only [hlen,ho.high]
  have h₂ := (r.interval hx).2
  have hj' := hj.trans_lt (v n).inside
  have hw := Real.exp_pos x
  have hu : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans ((v n).p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans
      ((hN₀ _ hN' (v n).p.i ho.start.low).patch (v n).p.r _ hj')
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ hw.le hu (n := 2)]
  have he := h₀ r ho hj hx hu hπ (Force.peeling x) (by unfold radiusTime; ring) ht
  have he' := h₁ r ho hj hx hu hπ (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  have hp := (hh j hj x (scan_arc hj hx)).2
  rw [PeelPoints,track_field r ho hj hx] at hp
  have hr := hn hw hu (Force.peeling x) (min_le_right e.z 1) he
    (fun z => hs x hu hd _ (he' z)) (μ := supply P)
    (fun z hz' => hp z ⟨hz'.1,hz'.2.trans (min_le_left _ _)⟩)
  have ht' : radiusTime x/16 ≤ (Real.exp x)^2 := by
    unfold radiusTime
    linarith only [sq_nonneg (Real.exp x)]
  exact shift_time (by change radiusTime x/16+radiusTime x/16 = radiusTime x/8; ring)
    (hc' hw (Force.peeling x) ht' hN (r.measurable_field ho.regular hj hx) he hr K')

end SurveyRange
end Critical.Shield.Method

