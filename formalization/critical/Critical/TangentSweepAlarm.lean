import Critical.StripAllInward

noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepAlarmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {R A u x y : ℝ}

variable {rates : Contact.Rates} {L : ℝ} {e : TailRange}

theorem sweep_alarm_budget (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/6)^(1/4:ℝ)*K ∧ 8*(20*β)*K < 1/100 := by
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

theorem sweep_all_inward (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 2*β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m,
      a.i.length = N → AdmissibleRecord W φ q m L B J a →
        Inward a P R ((rateAt l).height φ β J) := by
  obtain ⟨K,hK,hm,hk⟩ := sweep_alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 2*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  filter_upwards [uniform_closed W φ m L hl d hb hT] with l he
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_ge_atTop (40:ℝ)] with R hR hp
  filter_upwards [Vary.large_height φ (rateAt l) q.beta (2*R)] with J hJ
  obtain ⟨e,h,hmean⟩ := he J
  filter_upwards [inward hl hb d hh hK hk' hT h (hmean K hm)] with N hN
  intro a ha hr
  exact hN a ha hr R hR hp (by linarith only [hJ,hp])

end Critical.Shield.Method.MeanPath
