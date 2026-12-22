import Critical.JointHighAdded

/-! No surviving mask source at a fixed relative time. First localize
the moving response, then use the deterministic cancellation of all
the recent masks on the support of the same cutoff. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    {ω : ℕ → Space Ω}

include a in
theorem cancellation (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms)
    (c : Lens) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ u, (v n).added d (ω n) ((v n).localizer c u) = 0 := by
  let ℓ := Real.sqrt (a.depth d)
  have hl : 0 < ℓ := Real.sqrt_pos.mpr (a.depth_pos _)
  have hh : Tendsto (fun n => (v n).N^23) atTop atTop :=
    (tendsto_pow_atTop (by decide : (23:ℕ) ≠ 0)).comp a.large
  have he := (a.ratio d).sqrt
  filter_upwards [hz,hh.eventually_gt_atTop 2,hh.eventually_gt_atTop (2+c.width/(ℓ/2)),
    he.eventually (lt_mem_nhds (half_lt_self hl))] with n hn h₁ h₂ ht
  intro u
  apply (a.valid n).added_zero hn h₁.le c d _ u
  have hx : c.width < ((v n).N^23-2)*(ℓ/2) :=
    (div_lt_iff₀ (half_pos hl)).mp (by linarith only [h₂])
  have hy := hx.trans_le (mul_le_mul_of_nonneg_left ht.le (sub_nonneg.mpr h₁.le))
  rw [Real.sqrt_div (show 0 ≤ (v n).pastTime d from ((v n).a.r.pos _).le),radiusTime,
    Real.sqrt_sq (Real.exp_pos _).le,← mul_div_assoc,lt_div_iff₀ (Real.exp_pos _)] at hy
  linarith only [hy]

include a in
theorem eliminate (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms)
    (d : ℕ) (f : EuclideanRealL2) :
    Tendsto (fun n => radiusTime (v n).x • (v n).added d (ω n) ((v n).solution (ω n) f))
      atTop (𝓝 0) := by
  let t (n : ℕ) := radiusTime (v n).x
  let r (n : ℕ) := (v n).pastTime d
  let u n := (v n).solution (ω n) f
  let V n := (v n).added d (ω n)
  let A := (↑d+2) * (4*q.setup.M)
  have hA : 0 ≤ A := by have := q.setup.nonneg; unfold A; positivity
  have ht : Tendsto (fun n => r n * ‖V n (u n)‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let δ := ε/(A+1)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨c,hc⟩ := localized a.valid a.large ω f hd
    filter_upwards [hc,a.cancellation hz c d] with n hn ha
    have hr : 0 < r n := (v n).a.r.pos _
    have hb : r n * ‖V n‖ ≤ A := (a.valid n).added_norm _ d
    let y := (v n).localizer c (u n)
    have hy : V n (u n) = V n (u n-y) := by rw [map_sub,show V n y = 0 from ha _,sub_zero]
    rw [dist_zero_right,Real.norm_of_nonneg (mul_nonneg hr.le (norm_nonneg _)),hy]
    refine (mul_le_mul_of_nonneg_left ((V n).le_opNorm _) hr.le).trans_lt ?_
    rw [← mul_assoc]
    refine (mul_le_mul hb hn.2 (norm_nonneg _) hA).trans_lt ?_
    have he : δ*(A+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hd]
  have hw := ht.div (a.ratio d) (a.depth_pos d).ne'
  rw [zero_div] at hw
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hw.congr fun n => ?_)
  have hr : 0 < r n := (v n).a.r.pos _
  have hs : 0 < t n := Mass.pos _
  change r n*‖V n (u n)‖/(r n/t n) = ‖t n • V n (u n)‖
  rw [norm_smul,Real.norm_of_nonneg hs.le]
  field_simp
  ring

end Journey
end PointCut.Look
end Critical.Shield.Method
