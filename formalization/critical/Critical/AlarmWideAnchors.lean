import Critical.AlarmWideRecord

/-! Initial and retained cumulant estimates on a mesh calibrated at
any allowed logarithmic scale. No control of the trajectory after a
pending alarm is needed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmWideAnchorsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

namespace SurveyRange

open OffBall.Source.Boot
private theorem seed {n : ℕ} (hn : 3 ≤ n) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ k, WideRecord W φ m L B J (v k).p) :
    ∀ᶠ k in atTop, ∀ r : (v k).Retained, r.SeedHeight n 1 := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨C,hC,h⟩ := start_bound φ m J hα hb hn
  filter_upwards [hl.eventually (seed_power C hC n),
    hl.eventually (Record.coupling_rates zero_lt_one),
    hl.eventually_ge_atTop (2*(φ.radius+3)),hl.eventually_ge_atTop (2*Real.pi)]
    with k hk hg h₁ h₂
  intro r z
  let i := (v k).p.i
  obtain ⟨c,hc,hm⟩ := (ha k).born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*(φ.radius+3) ≤ i.length at h₁
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start (v k)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    change 2*Real.pi ≤ i.length at h₂
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(1/16*(Real.exp (start (v k)))^2) ≤ 1 := by
    linarith only [pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)]
  have hr : r.logRadius 0 = start (v k) := by
    rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
    rfl
  rw [seed_identity hc.origin,one_mul,hr]
  exact (h W (v k) hc hclear hπ ht (hg _ (ha k).corridor).2.1 hm
    (fun j => (z (j,false),z (j,true)))).trans
      (div_le_div_of_nonneg_right (hk (ha k).corridor) (by positivity))

theorem lower (h : SurveyRange W φ m L B J scope rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, (v n).Trusted) :
    ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Lower := by
  filter_upwards [h.survey hl ha 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hp
  intro r
  have hc := hp (h.record _ (v n).allowed).corridor
  constructor
  · intro j hj x hx
    have hh := (hn j (hj.trans r.prior) x (scan_arc (hj.trans r.prior) (retained_arc r hj hx))).1.first
    rw [retained_field (h.record _ (v n).allowed).origin r hj hx] at hh
    rw [cost_first_zero]
    exact hh.trans hc.1
  · intro j hj x hx
    have hh := (hn j (hj.trans r.prior) x (scan_arc (hj.trans r.prior) (retained_arc r hj hx))).1.pair
    rw [retained_field (h.record _ (v n).allowed).origin r hj hx] at hh
    rw [pair_cost_zero,← mul_div_assoc]
    exact hh.trans (div_le_div_of_nonneg_right hc.2 (by norm_num))

theorem anchors (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (d : Family m)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, (v n).Trusted)
    (step : ∀ n, (v n).Retained) : Anchors W φ (L+1) B step := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.hierarchy W φ m (L+1) B d.profiles d.moving
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have he (n) := h.record _ (v n).allowed
  obtain ⟨r⟩ := WideRecord.reference hl he
  refine BareSources.anchors ?_ d.profiles d.moving hl r
  refine ⟨|J| *(2*Real.pi)^2,?_⟩
  filter_upwards [WideRecord.size hl he,hl.eventually hh,h.survey hl ha K hK,
    h.lower hl ha,seed (le_refl 3) hb hl he,seed (show 3 ≤ 4 by decide) hb hl he]
      with n hc hh hp hh' h₃ h₄
  obtain ⟨c,hc,_,hu⟩ := hc
  refine ⟨⟨c,hc,hu⟩,hh (step n) hc.origin rfl ?_ (h₃ _) (h₄ _) (hh' _)⟩
  intro j hj x hx z hz
  have hy := hj.trans (step n).prior
  have hh := (hp j hy x (scan_arc hy (retained_arc (step n) hj hx))).2
  rw [PeelPoints,retained_field hc.origin (step n) hj hx] at hh
  exact hh z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

open Contact.HeatBudget
theorem vanishing (h : SurveyRange W φ m L B J scope rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, (v n).Trusted)
    (hmv : MovingProbes m) (d : RareWeightedProbeFamily) {α : ℝ} (hα : 0 < α) (h₁ : 1/8 ≤ α) :
    OffBall.Source.Scan.Vanishing v d hα := by
  filter_upwards with j
  intro R Q i k
  let f := d.asLp R i
  let g := d.asLp Q k
  let C := Real.exp (2*j)
  have he : Tendsto (fun n => C*(tiny (length v n)^496/2)*‖g‖*‖f‖) atTop (𝓝 0) := by
    simpa only [zero_pow (show (496:ℕ) ≠ 0 by decide),zero_div,mul_zero,zero_mul,Function.comp_def]
      using (((((tiny_zero.comp hl).pow 496).div_const 2).const_mul C).mul_const ‖g‖).mul_const ‖f‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [h.survey hl ha 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hq
  have hj : (v n).j-j ≤ (v n).j := Nat.sub_le _ _
  have hx := scan_arc hj (x := top (v n) j)
    (right_mem_Icc.mpr ((full (v n)).ordered _ hj))
  have hs := (hn _ hj _ hx).1.first
  have ho := (h.record _ (v n).allowed).origin
  rw [stamp_field ho j,top_time] at hs
  have hh := hs.trans (hq (h.record _ (v n).allowed).corridor).1
  rw [show (7:ℕ) = 4*1+3 from rfl,quota_eq (v n).p.i.length_pos] at hh
  rw [sub_zero,Real.norm_eq_abs]
  exact (stamp_mean ho hmv j hα h₁ f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le) (norm_nonneg _))
    (norm_nonneg _))

end SurveyRange
end Critical.Shield.Method

