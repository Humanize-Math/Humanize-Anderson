import Critical.AlarmColumnChanges
import Critical.AlarmTransportLocal
import PAM4D.MixedDiagonalWeight

/-! Removing the diagonal heat kernel preserves the first-moment
localization bound, with a universal loss. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance colDiagonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance colDiagonalNeg : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => volume) (fun _ => Measure.measurePreserving_neg
      (volume : Measure (AddCircle (1:ℝ))))).map_eq
set_option maxHeartbeats 920000



theorem localized_diagonal : ∃ J : ℝ, 1 ≤ J ∧ ∀ x, LocalizedCost x J (diagonal x) := by
  obtain ⟨K,hK,hh⟩ := compactTorusHeat4_scaled_weighted 1
  refine ⟨1+2*K,by linarith only [hK],?_⟩
  intro x
  let w := Real.exp x
  have hw : 0 < w := Real.exp_pos _
  let t := radiusTime x/4
  have ht : 0 < t := by unfold t; have := pos x; positivity
  let f (z : UnitTorus) := uvScaledRelativeWeight w 1 z * compactTorusHeat4 1 t z
  have he : (∫ z, f z) = volumeCost (diagonal x) + firstMoment (diagonal x)/w := by
    rw [firstMoment,← integral_div,volumeCost,← integral_add
      ((Lp.memLp (diagonal x)).integrable (by norm_num)).norm
      ((first_integrable (diagonal x)).div_const _),← integral_sub_left_eq_self f volume 0]
    apply integral_congr_ae
    filter_upwards [eventuallyEq_physicalHeatVector ht (0:UnitTorus)] with z hz
    unfold f
    rw [diagonal,hz,torusHeatKernel,Complex.norm_real]
    dsimp only
    rw [Real.norm_of_nonneg
      (show 0 ≤ compactTorusHeat4 1 t (0-z) from periodHeat4Real_nonneg _ _ _)]
    rw [uvScaledRelativeWeight,pow_one,
      dist_zero_right,zero_sub,norm_neg]
    ring
  have h₀ : Real.sqrt t/w ≤ 1 := by
    rw [div_le_one hw]
    apply Real.sqrt_le_iff.mpr
    exact ⟨hw.le,by unfold t radiusTime w; linarith only [sq_nonneg (Real.exp x)]⟩
  have hb : (∫ z, f z) ≤ 2*K := by
    refine (hh (L := 1) hw ht).trans ?_
    rw [pow_one]
    linarith only [mul_le_mul_of_nonneg_left h₀ hK]
  rw [he,diagonal_cost] at hb
  refine ⟨by rw [diagonal_cost]; linarith only [hK],(div_le_iff₀' hw).mp ?_⟩
  linarith only [hb]

variable {x A B : ℝ} {u v : UnitTorusL2}

theorem LocalizedCost.sub (h : LocalizedCost x A u) (g : LocalizedCost x B v) :
    LocalizedCost x (A+B) (u-v) := by
  constructor
  · have hh := volumeCost_add_le u (-v)
    have he : volumeCost (-v) = volumeCost v := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg v] with z hz
      rw [hz,Pi.neg_apply,norm_neg]
    rw [← sub_eq_add_neg,he] at hh
    exact hh.trans (add_le_add h.size g.size)
  · have hh : firstMoment (u-v) ≤ firstMoment u+firstMoment v := by
      rw [firstMoment,firstMoment,firstMoment,← integral_add (first_integrable u) (first_integrable v)]
      refine integral_mono_ae (first_integrable _) ((first_integrable u).add (first_integrable v)) ?_
      filter_upwards [Lp.coeFn_sub u v] with z hz
      rw [hz,Pi.sub_apply,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    rw [mul_add]
    exact hh.trans (add_le_add h.moment g.moment)

theorem LocalizedCost.smul (h : LocalizedCost x A u) (c : ℂ) :
    LocalizedCost x (‖c‖*A) (c • u) := by
  constructor
  · rw [volumeCost_smul]
    exact mul_le_mul_of_nonneg_left h.size (norm_nonneg _)
  · have he : firstMoment (c • u) = ‖c‖*firstMoment u := by
      rw [firstMoment,firstMoment,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c u] with z hz
      rw [hz,Pi.smul_apply,norm_smul,mul_left_comm]
    rw [he,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.moment (norm_nonneg _)

theorem diagonal_remove {b J : ℝ} (h : LocalizedCost x A u)
    (hj : LocalizedCost x J (diagonal x)) (he : coeff (u-(b:ℂ) • diagonal x) 0 = 0) :
    |b| ≤ A ∧ LocalizedCost x ((1+J)*A) (u-(b:ℂ) • diagonal x) := by
  have hd : coeff (diagonal x) 0 = 1 := by
    have hu : coeff (diagonal x) 0 = (fog x 0:ℂ) := coeff_diagonal _ _
    simpa [fog,frequency,squareSum,periodicFrequency,gridPoint] using hu
  rw [coeff,inner_sub_right,inner_smul_right,← coeff,← coeff,hd,mul_one,sub_eq_zero] at he
  have hb := (coeff_le _ 0).trans h.size
  rw [he,Complex.norm_real,Real.norm_eq_abs] at hb
  have hJ := (volumeCost_pos _).trans hj.size
  refine ⟨hb,(h.sub (hj.smul (b:ℂ))).mono ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right hb hJ]

end Critical.Shield.Alarm.Mass
