import Critical.AlarmMorreyScale
import Critical.AlarmMorreyDyadic

/-! Uniform Morrey estimates in the moving chart for every fixed
number of backsteps. No assumptions on the number, locations or
probabilities of surviving cells enter this estimate. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


private theorem translate_mass (z y : UnitTorus) (r : ℝ) (u : UnitTorusL2) :
    torusLocalMass (unitGaugeCube y r 1) (torusTranslationIsometry (-z) u) =
      torusLocalMass (unitGaugeCube (y+z) r 1) u := by
  rw [torusLocalMass,torusLocalMass,← integral_indicator (measurableSet_unitGaugeCube _ _ _),
    ← integral_indicator (measurableSet_unitGaugeCube _ _ _)]
  conv_rhs => rw [← integral_add_right_eq_self (μ := (volume : Measure UnitTorus)) _ z]
  apply integral_congr_ae
  filter_upwards [torusTranslationIsometry_coe (-z) u] with x hx
  have he : x+z ∈ unitGaugeCube (y+z) r 1 ↔ x ∈ unitGaugeCube y r 1 := by
    change (∀ j, unitCutoffGauge (y+z) r (x+z) j ≤ 1) ↔ (∀ j, unitCutoffGauge y r x j ≤ 1)
    simp only [unitCutoffGauge_eq_sin_dist,Pi.add_apply,dist_add_right]
  rw [sub_neg_eq_add] at hx
  by_cases h : x ∈ unitGaugeCube y r 1
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mpr h),hx]
  · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (mt he.mp h)]

namespace Series
variable (x : Series v z)

private theorem time_cap {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (d : ℕ)
    (hh : 2*(R*s)^2 = ((1+q.setup.g)^d)⁻¹) (j n : ℕ) :
    2*(R*(s*(1/2:ℝ)^j/(windows v z n).L))^2 ≤ ((x.track n).level d).s := by
  let w := windows v z n
  have hw : 0 < w.L := w.lpos
  have hu : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine le_trans ?_ ((x.track n).bottom d)
  change 2*(R*(s*(1/2:ℝ)^j/w.L))^2 ≤ ((1+q.setup.g)^d)⁻¹*w.t
  calc
    _ ≤ 2*(R*(s*1/w.L))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hs.le) hw.le) hR.le) _) (by norm_num)
    _ = _ := by rw [← hh,← w.inv_sq]; ring

theorem dyadic_mass (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (d : ℕ) (f : EuclideanRealL2) :
    ∃ s M q : ℝ, 0 < s ∧ 0 ≤ M ∧ 1/2 ≤ q ∧ q < 1 ∧ ∀ j : ℕ, ∀ᶠ n in atTop, ∀ y,
      torusLocalMass (unitGaugeCube y (s*(1/2:ℝ)^j/(windows v z n).L) 1)
        ((x.track n).u d f:UnitTorusL2) ≤ M*q^j := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hl (fun n => (hr n).high)
  obtain ⟨R,c,hR,hc,hLoc⟩ := Morrey.local_gap (mul_pos (by norm_num : (0:ℝ)<5) q.setup.pos)
  have hg := q.setup.ratio
  let s := Real.sqrt (((1+q.setup.g)^d)⁻¹/2)/R
  have hs : 0 < s := by dsimp [s]; positivity
  have hh : 2*(R*s)^2 = ((1+q.setup.g)^d)⁻¹ := by
    dsimp [s]
    rw [mul_div_cancel₀ _ hR.ne',Real.sq_sqrt (by positivity)]
    ring
  have hGap (j : ℕ) : ∀ᶠ n in atTop, Morrey.LocalGap ((x.track n).level d).A
      (s*(1/2:ℝ)^j/(windows v z n).L) c := by
    have hu : Tendsto (fun n => R*(s*(1/2:ℝ)^j/(windows v z n).L)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := s*(1/2:ℝ)^j) |>.div_atTop hp).const_mul R
    have hv := hu.const_mul (2*Real.pi)
    rw [mul_zero] at hv
    filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one),
      hv.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
    have hi := (windows v z n).lpos
    refine hLoc (a := (v n).p.a) (by positivity) hn.le hm.le ?_
    rw [show 2*(5*q.setup.δ) = 10*q.setup.δ by ring]
    exact (x.track n).preceding d (hr n) (by positivity) (x.time_cap hR hs d hh j n)
  obtain ⟨M,q,hM,hq,hq',hu⟩ := Morrey.dyadic (u := fun n => (x.track n).u d f) hs hc
    (fun n => (windows v z n).lpos) (fun n => (v n).p.toll_nonneg) (toll_small hr hl)
    (fun n => (x.track n).decomposed d (hr n)) hGap (x.bound d f)
    (fun n => (x.track n).source_bound d f)
  exact ⟨s,M,q,hs,hM,hq,hq',hu⟩

theorem morrey_uniform (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1/2 ∧ 0 ≤ C ∧
      (∀ y : Coordinates 4, ∀ r > 0, (∫ t in Metric.closedBall y r, (x.R d f t)^2) ≤ C*r^(2*ω)) ∧
      ∀ r > 0, ∀ᶠ n in atTop, ∀ y : Coordinates 4,
        (∫ t in Metric.closedBall y r,
          ((windows v z n).view ((x.track n).u d f) t)^2) ≤ C*r^(2*ω) := by
  obtain ⟨s,M,q',hs,hM,hq,hq',hu⟩ := x.dyadic_mass hr hl d f
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period hl (fun n => (hr n).high)
  refine exists_rareMorrey_of_dyadic_physical_mass_uniform
    (fun n => (windows v z n).L) (fun n => ⟨(windows v z n).lpos⟩) hp
    (fun n => torusTranslationIsometry (-(windows v z n).z) ((x.track n).u d f)) (x.R d f)
    (B := (10*q.setup.δ)⁻¹ * ‖f‖) hs hM ?_ hq hq' (fun k => (x.limits d).weak k f) ?_
  · intro n
    rw [LinearIsometryEquiv.norm_map]
    exact x.bound d f n
  · intro j
    filter_upwards [hu j] with n hn
    intro y
    rw [translate_mass]
    exact hn _

theorem morrey (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    ∃ ω C : ℝ, 0 < ω ∧ 0 ≤ C ∧ ∀ (y : Coordinates 4) {r : ℝ}, 0 < r →
      (∫ t in Metric.closedBall y r, (x.R d f t)^2) ≤ C*r^(2*ω) := by
  obtain ⟨ω,C,hω,_,hC,h,_⟩ := x.morrey_uniform hr hl d f
  exact ⟨ω,C,hω,hC,fun y _ => h y _⟩

end Series
end Critical.Shield.Alarm

