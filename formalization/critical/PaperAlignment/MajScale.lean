import PaperAlignment.MajSeries

/-! Scale a decomposition without changing any of its spatial sets. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))

variable {c : ℝ}

theorem scale_moment (hp : 0 < p) (hc : 0 ≤ c) (hn : ∀ x, 0 ≤ F x)
    (hi : Integrable (fun x => F x ^ p) μ) :
    Integrable (fun x => (c*F x) ^ p) μ ∧ moment μ p (fun x => c*F x) = c*moment μ p F := by
  constructor
  · simpa only [Real.mul_rpow hc (hn _)] using hi.const_mul (c^p)
  unfold moment
  simp_rw [Real.mul_rpow hc (hn _)]
  rw [integral_const_mul,Real.mul_rpow (Real.rpow_nonneg hc _)
    (integral_nonneg (fun _ => Real.rpow_nonneg (hn _) _)),one_div,Real.rpow_rpow_inv hc hp.ne']

omit [SFinite π] in
theorem BallSeries.scaled (h : BallSeries W π ρ p F a b r Y R)
    (hp : 0 < p) (hc : 0 ≤ c) :
    BallSeries W π ρ p (fun z => c * F z) (c*a) (c*b) (c*r)
      (fun t z => c*Y t z) (fun z => c*R z) := by
  have he (t : Λ) := scale_moment hp hc (h.nonneg t) (h.first t)
  have he' (t : Λ) := scale_moment (by positivity : 0 < 2*p) hc (h.nonneg t) (h.second t)
  have hr := scale_moment hp hc h.error_nn h.error_int
  refine ⟨measurable_const.mul h.measured,fun _ => mul_nonneg hc (h.positive _),
    measurable_const.mul h.joint,fun _ _ => mul_nonneg hc (h.nonneg _ _),?_,
    fun t => (he t).1,fun t => (he' t).1,measurable_const.mul h.error,
    fun _ => mul_nonneg hc (h.error_nn _),hr.1,?_,?_,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨u,hu⟩ := h.ball t
    exact ⟨u,fun x y h => congrArg (c*·) (hu x y h)⟩
  · simp_rw [fun t => (he t).2]
    exact h.int_a.const_mul c
  · simp_rw [fun t => (he' t).2]
    exact h.int_b.const_mul c
  · simp_rw [fun t => (he t).2]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.bound_a hc
  · simp_rw [fun t => (he' t).2]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.bound_b hc
  · exact hr.2.trans_le (mul_le_mul_of_nonneg_left h.bound_r hc)
  · filter_upwards [h.major] with z hz
    rw [integral_const_mul,←mul_add]
    exact mul_le_mul_of_nonneg_left hz hc

end Critical.Majorant