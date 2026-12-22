import Critical.TransitPointSpread
import Critical.SeedVolume
import Critical.TangentStartIntegral

noncomputable section
namespace Critical.Shield.Density
open PAM4D FixedMass MeasureTheory Filter Metric Function
open scoped FixedMass ContinuousMap
local instance ovSensorLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
variable (d : Density) {w : ℝ} (hw : 0 < w)
local notation "ν" => (volume : Measure UnitTorus)

theorem spread_local (hu : w ≤ 1) {R : ℝ} {a x : UnitTorus} (ha : dist a x ≤ R*w)
    {F G : UnitTorus → ℝ} (hg : Integrable G ν) (hn : ∀ y, 0 ≤ G y)
    (hf : ∀ y, dist y a ≤ w → ‖F y‖ ≤ G y) :
    ‖d.spread hw F a‖ ≤ (d.squareConstant/w^4) * ∫ y in ball x ((R+2)*w), G y ∂ν := by
  let S := ball x ((R+2)*w)
  have hc := div_nonneg d.squareConstant_nonneg (pow_nonneg hw.le 4)
  by_cases hi : Integrable (fun y => F y • d.sectionAt hw y) ν
  · change ‖ContinuousMap.evalCLM ℝ a (d.spread hw F)‖ ≤ _
    rw [spread,← (ContinuousMap.evalCLM ℝ a).integral_comp_comm hi,
      ← integral_indicator measurableSet_ball,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      ((ContinuousMap.evalCLM ℝ a).integrable_comp hi).norm
      ((hg.indicator measurableSet_ball).const_mul _) ?_)
    intro y
    change ‖F y * d.ρ hw (a,y)‖ ≤ _ * S.indicator G y
    rw [norm_mul,Real.norm_of_nonneg (d.nonneg hw a y)]
    rcases le_or_gt (dist y a) w with hy|hy
    · have hS : y ∈ S := mem_ball.mpr ((dist_triangle y a x).trans_lt
        (by linarith only [hy,ha,hw]))
      rw [Set.indicator_of_mem hS,mul_comm]
      exact mul_le_mul (d.point_bound hw hu a y) (hf y hy) (norm_nonneg _) hc
    rw [d.support hw a y (by rwa [dist_comm]),mul_zero]
    exact mul_nonneg hc (Set.indicator_nonneg (fun z _ => hn z) _)
  rw [spread,integral_undef hi,ContinuousMap.zero_apply,norm_zero]
  exact mul_nonneg hc (integral_nonneg hn)

open Trajectory.FirstContact.Outer.Start
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}

theorem integrate_restricted (Q : Measure UnitTorus) [IsFiniteMeasure Q]
    (F : Ω → UnitTorus → ℝ) (hF : Measurable (uncurry F)) (hF₀ : ∀ z x, 0 ≤ F z x)
    {B : ℝ} (hb : 0 ≤ B) (hbound : ∀ z, ∃ d : ℝ, ∀ x, F z x ≤ d) {p : ℕ} (hp : 0 < p)
    {E : Set Ω} (hm : ∀ x, eLpNorm (fun z => F z x) p ((P:Measure Ω).restrict E)
      ≤ ENNReal.ofReal B) :
    eLpNorm (fun z => ∫ x, F z x ∂Q) p ((P:Measure Ω).restrict E)
      ≤ ENNReal.ofReal (Q.real Set.univ * B) := by
  classical
  let S := toMeasurable (P:Measure Ω) E
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  rw [← Measure.restrict_toMeasurable,← eLpNorm_indicator_eq_eLpNorm_restrict hs]
  let G (z : Ω) (x : UnitTorus) := S.indicator (fun u => F u x) z
  have he : S.indicator (fun z => ∫ x, F z x ∂Q) = fun z => ∫ x, G z x ∂Q := by
    funext z
    by_cases hz : z ∈ S <;> simp [G,hz]
  rw [he]
  refine integrate Q G ?_ (fun _ _ => Set.indicator_nonneg (fun z _ => hF₀ z _) _) hb ?_ hp ?_
  · have hh : uncurry G = (Prod.fst ⁻¹' S).indicator (uncurry F) := by
      ext z
      simp only [uncurry,G,Set.indicator,Set.mem_preimage]
    rw [hh]
    exact hF.indicator (hs.preimage measurable_fst)
  · intro z
    obtain ⟨d,hd⟩ := hbound z
    refine ⟨max d 0,fun x => ?_⟩
    by_cases hz : z ∈ S
    · exact (Set.indicator_of_mem hz _).trans_le ((hd x).trans (le_max_left _ _))
    exact (Set.indicator_of_not_mem hz _).trans_le (le_max_right _ _)
  intro x
  have hx := hm x
  rw [← Measure.restrict_toMeasurable,← eLpNorm_indicator_eq_eLpNorm_restrict hs] at hx
  exact hx
  all_goals exact measure_ne_top _ _

end Critical.Shield.Density
