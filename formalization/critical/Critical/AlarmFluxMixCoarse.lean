import Critical.AlarmFluxMixProject
import Critical.AlarmFluxMixScatter

/-! A measurement at the outer radius is small if the centered
column at a smaller radius has a spatial mixing estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance mixCoarseInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance mixCoarseInstTopo : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance mixCoarseInstIsPr : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {b H M D α w A : ℝ}

theorem scatter_int (hw : 0 < w)
    {F : Z → UnitTorus → ℂ}
    (h : ColumnMix μ F (M/w^2) (M/w^2) D α w)
    (hm : Measurable (Function.uncurry F))
    (ν : Measure UnitTorus) [IsProbabilityMeasure ν]
    {g : UnitTorus → ℝ} (hg : Measurable g) (hA : 0 ≤ A) (ha : ∀ p, |g p| ≤ A) :
    Integrable (fun z => ‖∫ p, (↑(g p*w^2):ℂ) * F z p ∂ν‖) μ := by
  let X (z : Z) (p : UnitTorus) := (↑(g p*w^2):ℂ) * F z p
  have hm' : Measurable (Function.uncurry X) :=
    (Complex.continuous_ofReal.measurable.comp ((hg.comp measurable_snd).mul_const _)).mul hm
  have hx (z p) : ‖X z p‖ ≤ A*M := by
    unfold X
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg w)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (ha _) (sq_nonneg _)) ((h.size p).size z)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  refine Integrable.norm ((integrable_const (A*M)).mono'
    hm'.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (.of_forall ?_))
  intro z
  exact (norm_integral_le_of_norm_le (integrable_const _) (.of_forall (hx z))).trans_eq (by simp)

theorem mix_heat_coarse (hb : 0 < b) (hH : 0 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {x y : ℝ}, Real.exp x ≤ Real.exp y / 2 → Real.exp y ≤ 1/2 →
      (∀ z p l, |raw (Force.eighth x) (V z) (p,l)| ≤
        H*(Real.exp x)⁻¹^6*edge b (Real.exp x) p l) →
      ∀ {F : Z → UnitTorus → ℂ}, (∀ z p, readRow p (raw (Force.eighth x) (V z)) = F z p) →
      Measurable (Function.uncurry F) →
      ColumnMix μ F (M/(Real.exp x)^2) (M/(Real.exp x)^2) D α (Real.exp x) →
      ∀ p l, (∫ z, |heatPoint y p l ((Real.exp x)^2 • V z)| ∂μ) ≤ C*(Real.exp x/Real.exp y) := by
  obtain ⟨A,hA,hg⟩ := bump_bound
  obtain ⟨E,hE,hc⟩ := first_edge hb
  obtain ⟨G,hG,hp⟩ := exists_integral_physicalHeatProbe_exp_distance_le
    (by norm_num : (0:ℝ)<1/8) (by norm_num) hα
  let B := 1+Real.sqrt (A^2*M^2*(3+Real.exp (α*D))*G)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A*H*E+B,by positivity,?_⟩
  intro Z _ μ _ V x y hxy hy hV F hF hm h p l
  let w := Real.exp x
  let r := Real.exp y
  let t := 1/8*(r^2-w^2)
  have hw : 0 < w := Real.exp_pos _
  have hr : 0 < r := Real.exp_pos _
  have ht₀ : r^2/16 ≤ t := by
    unfold t
    nlinarith only [pow_le_pow_left₀ hw.le hxy 2,sq_nonneg r]
  have ht₁ : t ≤ 1 := by
    unfold t
    nlinarith only [pow_le_pow_left₀ hr.le hy 2,sq_nonneg w]
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht₀
  have he : t + radiusTime x/8 = radiusTime y/8 := by
    change t+w^2/8 = r^2/8
    unfold t
    ring
  let g (a) := r^4 * bump t l a
  have hg' : Continuous g := continuous_const.mul (bump_cont ht l)
  have hg₀ (a) : |g a| ≤ A := by
    unfold g
    rw [abs_mul,abs_of_pos (by positivity : 0 < r^4)]
    exact (mul_le_mul_of_nonneg_left (hg hr ht₀ ht₁ l a a).1
      (by positivity : 0 ≤ r^4)).trans_eq (by field_simp)
  have hg₁ (a b) : |g b - g a| ≤ A*(dist a b/r) := by
    unfold g
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < r^4)]
    refine (mul_le_mul_of_nonneg_left (hg hr ht₀ ht₁ l b a).2
      (by positivity : 0 ≤ r^4)).trans_eq ?_
    rw [dist_comm b a,← mul_assoc]
    congr 1
    field_simp
  let ν := physicalHeatProbeMeasure t p
  letI : IsProbabilityMeasure ν := physicalHeatProbeMeasure_isProbability ht p
  have hsi := scatter_int hw h hm ν hg'.measurable hA hg₀
  have hsc := scatter hG hD hw hr hα hM h hm ν (hp hr hw hy hxy p p) hg'.measurable hA hg₀
  have h₀ (z) : |heatPoint y p l (w^2 • V z)| ≤
      A*H*E*(w/r) + ‖∫ a, (↑(g a*w^2):ℂ) * F z a ∂ν‖ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    have heq := project ht he (V z) p l
    dsimp only at heq
    unfold w
    rw [heq]
    have hn (a b : ℂ) : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
      simpa only [sub_add_cancel] using norm_add_le (a-b) b
    refine (hn _ _).trans (add_le_add ?_ le_rfl)
    simp_rw [← hF]
    exact row_freeze ν hw hr hA hH (hc hw) _ (hV z) g hg' hg₁
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((integrable_const _).add hsi) (.of_forall h₀)).trans ?_
  rw [integral_add' (integrable_const _) hsi,integral_const,measureReal_univ_eq_one,one_smul,
    add_mul]
  have hq : w/r ≤ 1 := (div_le_one hr).mpr (by change w ≤ r/2 at hxy; linarith only [hxy,hr])
  exact add_le_add le_rfl (hsc.trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (by positivity : 0 ≤ w/r) hq) hB))

end Critical.Shield.Alarm.OffBall.Source.Mark

