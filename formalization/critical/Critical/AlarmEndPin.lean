import Critical.AlarmEndShift

/-! Every externally pinned heat factor costs one inverse cell volume,
except for the endpoint used to anchor the translation integral. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 620000

variable {I : Type} [Fintype I] {κ W x J A α : ℝ} {C : Ends I → ℂ} {k : I → Node}
local notation "w" => Real.exp x

structure HeatBound (x κ A : ℝ) : Prop where
  large : 1 ≤ A
  bound : ∀ p y : UnitTorus, ‖torusHeatKernel 1 (radiusTime x/16) (p,y)‖ ≤
    A/(Real.exp x)^4 * Real.exp (-(9*κ)*(dist p y/Real.exp x))

theorem HeatBound.product (h : HeatBound x κ A) (k : I → Node) (z : Ends I) :
    ‖testing x k z‖ ≤ (A/w^4)^pins k * Real.exp (-(9*κ)*(offset k z/w)) := by
  have he (i : Foot) (u : UnitTorus) :
      ‖leg (radiusTime x/16) i u‖ ≤
        (A/w^4)^(i.elim 0 (fun _ => 1) : ℕ) * Real.exp (-(9*κ)*(drift i u/w)) := by
    cases i with
    | none => simp [leg,drift]
    | some p => simpa only [leg,drift,Option.elim_some,pow_one] using h.bound p u
  rw [testing_ends,norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => he (endpoint k i) (z i))).trans_eq ?_
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,← Finset.sum_div,
    pins,offset,Finset.prod_pow_eq_pow_sum]

theorem Price.integrate (d : Price κ w W C) (h : HeatBound x κ A) (b : SpatialCost κ J)
    (k : I → Node) (p : Pins k α) :
    ‖∫ z, testing x k z * C z‖ ≤
      ((A/w^4)^pins k) * Real.exp (-(2*κ)*(α/w)) * (W * (J*w^4)) := by
  letI : BorelSpace (Ends I) := ends_borel
  obtain ⟨⟨i,u,hi⟩,hp⟩ := p
  let M := (A/w^4)^pins k * Real.exp (-(2*κ)*(α/w))
  have hA := zero_le_one.trans h.large
  have hκ := b.positive
  have hm : 0 ≤ M := by unfold M; positivity
  have h₀ (z : Ends I) :
      ‖testing x k z * C z‖ ≤ M * (weighed κ w C z * radial κ w (z i-u)) := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (h.product k z) (norm_nonneg _)).trans ?_
    have he : Real.exp (-(9*κ)*(offset k z/w)) ≤
        Real.exp (-(2*κ)*(α/w)) * Real.exp (4*κ*(extent z/w)) * radial κ w (z i-u) := by
      rw [radial_shift,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      simp only [← mul_div_assoc,← add_div]
      apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left (hp z) hκ.le,
        mul_le_mul_of_nonneg_left (offset_pin hi z) hκ.le]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ (A/w^4)^pins k)) (norm_nonneg _)).trans_eq ?_
    unfold M weighed
    ring
  have hc : Continuous (fun z : Ends I => weighed κ w C z * radial κ w (z i-u)) :=
    (weighed_cont d.cont).mul ((radial_cont _ _).comp ((continuous_apply i).sub continuous_const))
  refine (norm_integral_le_of_norm_le
    ((hc.integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)).const_mul M) (.of_forall h₀)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (d.pin (Real.exp_pos _) b i u) hm

end Critical.Shield.Alarm.Mass.Force
