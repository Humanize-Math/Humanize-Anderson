import Critical.AlarmFluxMixTape

/-! The first moment of a heat row at a jump. Integration of the
second microscopic endpoint gains exactly four spatial powers. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


theorem first_row :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
      {w A H : ℝ} {F : Z → Test}, 0 < w → 0 ≤ A → Measurable (joint F) →
      (∀ z p q, |F z (p,q)| ≤ H) →
      (∀ p q, (∫ z, |envelopeAt F id w p q z| ∂ν) ≤ A) →
      ∀ p, (∫ z, ‖readRow p (F z)‖ ∂ν) ≤ C*A/w^2 := by
  obtain ⟨C,hC,h⟩ := exists_integral_physicalNonlinearWeight_le
  refine ⟨C,hC,?_⟩
  intro Z _ ν _ w A H F hw hA hm hb he p
  letI : Fact (0 < 1/w) := ⟨by positivity⟩
  let f (z : Z) (q : UnitTorus) := |F z (p,q)|
  let u := (volume : Measure UnitTorus)
  have hi : Integrable (Function.uncurry f) (ν.prod u) := by
    refine (integrable_const H).mono' (hm.comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).abs.aestronglyMeasurable ?_
    exact .of_forall fun z => by
      change ‖|F z.1 (p,z.2)|‖ ≤ H
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hb _ _ _
  have hr (z : Z) : ‖readRow p (F z)‖ ≤ ∫ q, f z q ∂u := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [f,u,Complex.norm_real,Real.norm_eq_abs]
  have hu : Integrable (fun z => ‖readRow p (F z)‖) ν :=
    hi.integral_prod_left.mono' (readRow_measurable hm p).norm.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hr z)
  refine (integral_mono hu hi.integral_prod_left hr).trans ?_
  change (∫ z, ∫ q, f z q ∂u ∂ν) ≤ _
  rw [integral_integral_swap hi]
  let W (q : UnitTorus) := physicalNonlinearWeight w (dist p q)
  have hw' : Integrable W u :=
    ((continuous_physicalNonlinearWeight_dist hw).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi.integral_prod_right (hw'.const_mul (A/w^6)) ?_).trans ?_
  · intro q
    have hh := he p q
    let B := w^6*(1+dist p q/w)^16
    have hp : 0 < B := by unfold B; positivity
    have hh' (z : Z) : |envelopeAt F id w p q z| = B*f z q := by
      change |B * F z (p,q)| = B * |F z (p,q)|
      rw [abs_mul,abs_of_pos hp]
    simp_rw [hh'] at hh
    rw [integral_const_mul] at hh
    change (∫ z, f z q ∂ν) ≤ A/w^6 * physicalNonlinearWeight w (dist p q)
    rw [physicalNonlinearWeight,← div_eq_mul_inv,div_div]
    exact (le_div_iff₀' hp).mpr hh
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h hw p) (by positivity : 0 ≤ A/w^6)).trans_eq
    (by field_simp; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark

