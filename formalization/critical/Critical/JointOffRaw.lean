import Critical.JointOffEndpoint

/-! Initial branch of the off-ball estimate for the actual translated
Gaussian field, with arbitrary moving small-ball centers. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 92000

variable {β L B H : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ}

theorem raw_exterior (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shrink W φ (v n) (A n) (κ n))
    (f g : ℕ → Endpoint) :
    Exterior (supply P) (length v) H A (siteRaw W φ v f g) := by
  let z (n : ℕ) := -(v n).site.z
  let r (n : ℕ) := (v n).radius
  let i (n : ℕ) := (v n).p.i
  have hstr : ∀ᶠ n in atTop, (i n).strength^2 ≤ (2*Real.pi)^2 := by
    have hc : Tendsto (fun n => coefficient (a.G n)) atTop (𝓝 (2*Real.pi^2)) := by
      have hu : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
        Real.continuous_sqrt.comp (continuous_id.matrix_det)
      simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
        (((hu.tendsto _).comp a.near).const_mul (2*Real.pi^2))
    filter_upwards [hc.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn
    exact pow_le_pow_left₀ (i n).coupling_pos.le
      (Visit.Retained.strength_bound (hr n) (le_of_lt hn) (a.clock n)) _
  have hp := Visit.period hl (fun n => (hr n).start.high)
  choose y hy hi using fun n => (hs n).independent (z n)
  intro j ε hε
  obtain ⟨M,C,hC,hf⟩ := single (fun n => (v n).radius_pos) hp f g j
  let F n := Endpoint.diagonal f g (fun n => (v n).radius_pos) n j
  let G n := cutoff (κ n*r n) (y n) * F n
  let Y n := shifted W φ (i n) (z n) (G n)
  have he (n ω) : siteRaw W φ v f g n ω j - Y n ω =
      shifted W φ (i n) (z n) (F n-G n) ω := by

    exact (shifted_sub W φ (i n) (z n) (F n) (G n) ω).symm
  refine ⟨Y,?_,?_,.of_forall fun n => hi n _ _⟩
  · have hh : Tendsto (fun n => (2*Real.pi)^2 * ((8*κ n)^4*M^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 4 ≠ 0),zero_mul] using
        ((((hk.const_mul 8).pow 4).mul_const (M^2)).const_mul ((2*Real.pi)^2))
    have ht : Cheap (supply P) (length v) H
        (fun n => {ω | ε < |shifted W φ (i n) (z n) (F n-G n) ω|}) := by
      refine shifted_cheap W φ hH le_rfl (by simpa using hε) (i := i) hl z _ ?_
      intro b hb
      filter_upwards [hh.eventually (gt_mem_nhds hb),hstr,hf] with n hn hn' hd
      exact (mul_le_mul hn' (discarded (hy n) (v n).radius_pos (y n) (F n) hd.1)
        (sq_nonneg _) (sq_nonneg _)).trans hn.le
    simpa only [← he] using ht
  · refine shifted_cheap W φ le_rfl (show 0 ≤ (2*Real.pi)^2*C by positivity)
      (by simpa using hε) (i := i) hl z G ?_
    intro b hb
    filter_upwards [hstr,hf] with n hn hd
    exact (mul_le_mul hn ((reduced _ _ (F n)).trans hd.2)
      (sq_nonneg _) (sq_nonneg _)).trans hb.le

end Critical.Shield.Alarm.OffBall

