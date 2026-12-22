import Critical.TransitWideWeave
import Critical.TransitWideMode
import Critical.ScorePick

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWidePickInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
   {r : Contact.Rates} {j : ℕ}



namespace Unbalanced

variable {A : ℝ} {e' : TailRange}

private theorem stretch {a : Course (Space Ω) m} (h : Half.Domain W φ m L B J A a) (r : Contact.Rates) :
    Half.Domain W φ m L B (max (max J 1) A) A a ∧
      A ≤ r.height φ (β/2) (max (max J 1) A) := by
  let D := max (max J 1) A
  have he : J ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₀ : 0 ≤ D := zero_le_one.trans (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨?_,?_⟩
  · obtain ⟨hh,M,N,p,r',hn,ht,hd,hc,hx,hG,ha⟩ := h
    exact ⟨hh,M,N,p,r',hn,ht,hd,hc.trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _))
        (sq_nonneg _)),hx,hG,ha⟩
  exact le_trans (show A ≤ D from le_max_right _ _) (by
    unfold Contact.Rates.height
    apply le_max_of_le_left
    have := q.setup.beta
    linarith only [div_nonneg (add_nonneg (sq_nonneg φ.exists_initialNoiseTest_scale.choose) h₀)
      (half_pos this).le])

theorem initial_small (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, WideRecord W φ m L B J (v n).p) :
    ∀ᶠ n in atTop, Initial (v n) := by
  have ht : Tendsto (fun n => Real.sqrt (length v n)) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hl.eventually_ge_atTop (k^2)] with n hn
    exact Real.le_sqrt_of_sq_le hn
  filter_upwards [ht.eventually_ge_atTop (|J| *(2*Real.pi)^2)] with n hn
  obtain ⟨c,hc,h⟩ := (e n).born
  let i := (v n).p.i
  have hs : i.strength ≤ 2*Real.pi := (e n).corridor.strength
  refine ⟨c,hc,hs,?_⟩
  have ht' := Real.sqrt_pos.mpr i.length_pos
  have h₁ : |c-1| * i.ε^2 ≤ |J| *(i.strength/Real.sqrt i.length)^2 :=
    ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp h).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h₁ ht'.le).trans ?_
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_comm (i.strength^2),sq (Real.sqrt i.length),
    mul_div_mul_left _ _ ht'.ne',← mul_div_assoc,div_le_one ht']
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.coupling_pos.le hs 2)
    (abs_nonneg _)).trans hn


private theorem first_small (h : SurveyRange W φ m L B J (Half.Domain W φ m L B J A) rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, Half.Domain W φ m L B J A (v n).p) (hp : ∀ n, (v n).Trusted) :
    ∀ᶠ n in atTop, Tiny (v n) := by
  let u (n) : Visit (law P : Measure (Space Ω)) (Half.Domain W φ m L B J A) :=
    ⟨(v n).p,ha n,(v n).j,(v n).inside,(v n).u,(v n).past⟩
  have he : Tendsto (length u) atTop atTop := hl
  have hu : ∀ n, (u n).Trusted := hp
  filter_upwards [h.survey he hu 1 zero_lt_one,hl.eventually (low_quotas rates.L)] with n hn hq
  intro j
  have hj : (u n).j-j ≤ (u n).j := Nat.sub_le _ _
  have hx := scan_arc hj (x := Scan.top (u n) j)
    (right_mem_Icc.mpr ((full (u n)).ordered _ hj))
  have hs := (hn _ hj _ hx).1.first
  rw [stamp_field (h.origin _ (u n).allowed) j,top_time] at hs
  have hh := hs.trans (hq (ha n).record.corridor).1
  rw [show (7:ℕ) = 4*1+3 from rfl,quota_eq (u n).p.i.length_pos] at hh
  exact hh

theorem pick (hrange : Trajectory.Chart.SeedRange φ (Seed.copy W 0) (β/2) L B)
    (hd : β ≤ 10*q.δ)
    (hp : ∀ J, PeelControl W φ q.half m.half L B J rates e)
    (hz : e'.z ≤ 1) (pts : ∀ {D : ℝ} {scope : Course (Space Ω) m → Prop} {r : Contact.Rates},
      SurveyRange W φ m L B D scope r e → ∀ u : ℕ → Visit (law P : Measure (Space Ω)) scope,
      Tendsto (length u) atTop atTop → (∀ n, (u n).Trusted) →
      Scan.PointEstimates u e'.f e'.z e'.c)
    (hB : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hK : 1 < (β/6)^(1/4:ℝ)*K)
    {F : ℝ → Probes} (hr : Returns W φ m L B J T A F) (i : ℕ) :
    ∃ b, Chosen W φ m L B K T e' i F b := by
  choose v hn ha hi using hr
  let D := max (max J 1) A
  have hh (n) := stretch (ha n).1.1 rates
  have h := Half.range (hp D) hrange hd (hh 0).2
  let u (n) : Visit (law P : Measure (Space Ω)) (Half.Domain W φ m L B D A) :=
    ⟨(v n).p,(hh n).1,(v n).j,(v n).inside,(v n).u,(v n).past⟩
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have hu : Tendsto (length u) atTop atTop := hl
  have ht (n) : (u n).Trusted := (ha n).1.2
  have hf := h.mode_profile hB pr mv hK hu ht
  have hg := geometry (m := m) (W := W) (φ := φ) (L := L) (B := B) (J := J)
  have he := ((pts h u hu ht) (i+1) (by positivity)).and
    ((first_small h hl (fun n => (hh n).1) (fun n => (ha n).1.2)).and
      ((initial_small hl (fun n => (ha n).1.1.record)).and
      ((hl.eventually hg).and (hl.eventually_ge_atTop i))))
  obtain ⟨n,hz',hp',ht',hu',hg',hi'⟩ := (hf.and_eventually he).exists
  refine ⟨v n,hi',hz',hi n,(ha n).2,hu',ht',hg' _ le_rfl (ha n).1.1.record,?_⟩
  rw [min_eq_left hz]
  exact hp'

end Unbalanced
end Critical.Shield.Alarm.Selection
