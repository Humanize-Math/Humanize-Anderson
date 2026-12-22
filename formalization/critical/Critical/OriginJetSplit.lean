import Critical.OriginJetProfile

/-! A fixed decomposition into two admissible nonnegative mollifiers.
Both terms use the same radius and the same underlying white noise. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable (φ : UnitTorusMollifier)
local notation "E" => Coordinates 4

private theorem normalized {R : ℝ} (hr : 0 ≤ R) {F : E → ℝ}
    (hc : ContDiff ℝ ∞ F) (hn : ∀ z, 0 ≤ F z) (hp : 0 < F 0)
    (he : ∀ z, F (-z) = F z) (hs : ∀ z, R < ‖z‖ → F z = 0) :
    ∃ (m : UnitTorusMollifier) (c : ℝ), m.radius = R ∧ 0 < c ∧ ∀ z, F z = c*m.φ z := by
  let c := ∫ z, F z
  have ht : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) R) ?_
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hz (hs z h)
  have hc' : 0 < c := hc.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    ht hn (x := 0) hp.ne'
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  have hu (z) : |F z / c| ≤ |K| / c := by
    rw [abs_div,abs_of_pos hc']
    refine div_le_div_of_nonneg_right ?_ hc'.le
    by_cases hz : R < ‖z‖
    · rw [hs z hz,abs_zero]
      exact abs_nonneg _
    · rw [← Real.norm_eq_abs]
      exact (hK z (by rw [Metric.mem_closedBall,dist_zero_right];exact le_of_not_gt hz)).trans
        (le_abs_self K)
  have hm : (∫ z, F z / c) = 1 := by rw [integral_div];exact div_self hc'.ne'
  let m : UnitTorusMollifier :=
    ⟨fun z => F z / c,R,|K| / c,hr,fun z hz => by simp only [hs z hz,zero_div],hu,
      hc.div_const c,fun z => by simp only [he],fun z => div_nonneg (hn z) hc'.le,hm⟩
  exact ⟨m,c,rfl,hc',fun z => (mul_div_cancel₀ _ hc'.ne').symm⟩

open Alarm.Selection

structure JetSplit where
  up : UnitTorusMollifier
  down : UnitTorusMollifier
  a : ℝ
  b : ℝ
  positive : 0 < a
  positive' : 0 < b
  radius : up.radius = φ.radius+3
  radius' : down.radius = φ.radius+3
  value : ∀ z, jetProfile φ z = a*up.φ z - b*down.φ z

theorem jet_split : Nonempty (JetSplit φ) := by
  have hc := jetProfile_smooth φ
  have hr := φ.radius_nonneg
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:E) φ.radius).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  let D := fun z => (|K|+1)*box φ.radius z
  have hd : ContDiff ℝ ∞ D := contDiff_const.mul (box_smooth _)
  have hd' : ∀ z, 0 ≤ D z := fun z => mul_nonneg (by positivity) (box_range _ _).1
  have hd₀ : D 0 = |K|+1 := by
    unfold D
    rw [box_one hr (by rw [norm_zero]; positivity),mul_one]
  have hde (z) : D (-z) = D z := by simp only [D,box,Pi.neg_apply,neg_sq]
  have hds (z) (hz : φ.radius + 3 < ‖z‖) : D z = 0 := by
    unfold D
    rw [box_zero hr hz,mul_zero]
  have hn (z) (hz : ‖z‖ ≤ φ.radius) : 0 < D z + jetProfile φ z := by
    have hh := hK z (by rw [Metric.mem_closedBall,dist_zero_right];exact hz)
    unfold D
    rw [box_one hr (by linarith only [hz]),mul_one]
    rw [Real.norm_eq_abs,abs_le] at hh
    linarith only [hh,le_abs_self K]
  obtain ⟨d,b,hr',hb,hb'⟩ := normalized (R := φ.radius+3) (by positivity) hd hd'
    (by rw [hd₀]; positivity) hde hds
  obtain ⟨u,a,hr'',ha,ha'⟩ := normalized (R := φ.radius+3) (by positivity) (hd.add hc) (by
    intro z
    by_cases hz : ‖z‖ ≤ φ.radius
    · exact (hn z hz).le
    · simp only [jetProfile_outside φ z (lt_of_not_ge hz),add_zero]
      exact hd' z)
    (hn 0 (by rw [norm_zero];exact hr)) (fun z => by rw [hde,jetProfile_even])
    (fun z hz => by rw [hds z hz,jetProfile_outside φ z (by linarith only [hz]),add_zero])
  refine ⟨⟨u,d,a,b,ha,hb,hr'',hr',fun z => ?_⟩⟩
  rw [← ha',← hb']
  ring

end Critical.Shield.RollingNoise.Six
