import Critical.AnnulusFreeExponential
import Critical.AnnulusFreeGradientEighth
import Critical.SeedVolume

/-! The weighted volume of the active set at the scale of the final test
is controlled by its largest intersection with a single ball. -/
noncomputable section
namespace Critical.Shield.Spatial.Fourth
open PAM4D FixedMass MeasureTheory Metric Tangent.FreeSum
open scoped FixedMass InnerProductSpace
local instance gradientVolumeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r P : ℝ} {E : Set UnitTorus}

theorem averaged_volume (hk : 0 < κ) (hr : 0 < r) (hu : r ≤ 1/2)
    (he : MeasurableSet E) (hp : ∀ y, (ν).real (E ∩ ball y r) ≤ P) (x : UnitTorus) :
    (∫ z in E, Real.exp (-κ * (dist z x / r)) ∂ν) ≤
      Real.exp κ * decayVolume hk * P := by
  let f (z : UnitTorus) := Real.exp (-κ * (dist z x / r))
  let D := {w : UnitTorus × UnitTorus | w.1 ∈ E ∧ dist w.1 w.2 < r}
  let g (z y : UnitTorus) := D.indicator (fun w => f w.1) (z,y)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Integrable f ν := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : MeasurableSet D := (measurable_fst he).inter
    (measurableSet_lt (continuous_fst.dist continuous_snd).measurable measurable_const)
  have hg : Integrable (Function.uncurry g) ((ν).prod ν) :=
    ((hc.comp continuous_fst).integrable_of_hasCompactSupport
      (μ:=(ν).prod ν) (HasCompactSupport.of_compactSpace _)).indicator hd
  have hb : ∀ z, (∫ y, g z y ∂ν) = (2*r)^4 * E.indicator f z := by
    intro z
    rw [← Seed.ball_small z hr hu,← smul_eq_mul,← setIntegral_const,
      ← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    have hw : (z,y) ∈ D ↔ z ∈ E ∧ y ∈ ball z r := by
      change z ∈ E ∧ dist z y < r ↔ z ∈ E ∧ dist y z < r
      rw [dist_comm]
    unfold g
    by_cases hz : z ∈ E <;> by_cases hy : y ∈ ball z r <;> simp [hw,hz,hy]
  have hn : 0 ≤ P := measureReal_nonneg.trans (hp x)
  have hy (y : UnitTorus) : (∫ z, g z y ∂ν) ≤ Real.exp κ * P * f y := by
    have hw : (∫ z, g z y ∂ν) = ∫ z in E ∩ ball y r, f z ∂ν := by
      rw [← integral_indicator (he.inter measurableSet_ball)]
      rfl
    rw [hw]
    refine le_trans (setIntegral_mono_on hi.integrableOn
      (integrable_const (Real.exp κ * f y)) (he.inter measurableSet_ball) ?_) ?_
    · intro z hz
      unfold f
      rw [← Real.exp_add,Real.exp_le_exp]
      have h := div_le_div_of_nonneg_right
        ((dist_triangle y z x).trans (add_le_add ((dist_comm y z).trans_le (mem_ball.mp hz.2).le) le_rfl))
        hr.le
      rw [add_div,div_self hr.ne'] at h
      nlinarith only [mul_le_mul_of_nonneg_left h hk.le]
    · rw [setIntegral_const,smul_eq_mul,mul_left_comm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp y) (Real.exp_pos _).le)
        (Real.exp_pos _).le
  have hs : (2*r)^4 * (∫ z in E, f z ∂ν) ≤
      Real.exp κ * P * (decayVolume hk * r^4) := by
    rw [← integral_indicator he,← integral_const_mul]
    simp_rw [← hb]
    rw [integral_integral_swap hg]
    refine (integral_mono hg.integral_prod_right (hi.const_mul _) hy).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le hn)
    simpa only [f,dist_comm x] using decayVolume_bound hk hr x
  apply le_of_mul_le_mul_left _ (show 0 < (2*r)^4 by positivity)
  refine hs.trans ?_
  have hd' := decayVolume_nn hk
  nlinarith only [show 0 ≤ Real.exp κ * P * decayVolume hk * r^4 by positivity]

end Critical.Shield.Spatial.Fourth
