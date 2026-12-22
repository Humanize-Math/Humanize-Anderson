import Critical.AlarmMassSlots

/-! Variance perturbation without comparing the two means. At a
microscopic step the deterministic part of the change can be large,
so the estimate is invariant under subtracting a scalar. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory Set

set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {a b t : ℝ} {X Y : Z → ℝ}

theorem Moment.memLp {F : ℝ → Z → ℝ} (f : Moment a b F) (ht : t ∈ Icc a b) :
    MemLp (F t) 2 μ :=
  MemLp.of_bound (f.meas _ ht).aestronglyMeasurable f.bound
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact f.size _ ht z)

def Change (μ : Measure Z) (Y T : Z → ℝ) (H : ℝ) :=
  ∃ c ρ : ℝ, 0 < ρ ∧
    (1+ρ)*(∫ z, (T z-c)^2 ∂μ) + ρ^2 * variance Y μ ≤ ρ*H

private theorem point {ρ x y : ℝ} (hp : 0 < ρ) :
    ρ * |x^2-y^2| ≤ (1+ρ)*(x-y)^2 + ρ^2*y^2 := by
  rw [← abs_of_pos hp,← abs_mul,abs_le,abs_of_pos hp]
  constructor <;> nlinarith only [sq_nonneg (x-y+ρ*y),sq_nonneg (x-y-ρ*y),
    mul_nonneg hp.le (sq_nonneg (x-y))]

theorem Change.bound {H : ℝ} {T : Z → ℝ} (h : Change μ Y T H)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (he : ∀ᵐ z ∂μ, X z-Y z = T z) :
    |variance X μ-variance Y μ| ≤ H := by
  obtain ⟨c,ρ,hρ,hh⟩ := h
  let W (z : Z) := X z - Y z - c
  have hw : MemLp W 2 μ := (hx.sub hy).sub (memLp_const c)
  have hew : (∫ z, W z ∂μ) = (∫ z, X z ∂μ) - (∫ z, Y z ∂μ) - c := by
    unfold W
    have hs : Integrable (fun z => X z - Y z) μ := (hx.sub hy).integrable one_le_two
    rw [integral_sub hs (integrable_const _),
      integral_sub (hx.integrable one_le_two) (hy.integrable one_le_two),
      integral_const,measureReal_univ_eq_one,one_smul]
  let R (f : Z → ℝ) (z : Z) := f z - ∫ w, f w ∂μ
  have hi {f : Z → ℝ} (hf : MemLp f 2 μ) :
      Integrable (fun z => (R f z)^2) μ := (hf.sub (memLp_const _)).integrable_sq
  have hk : ρ * |variance X μ - variance Y μ| ≤
      (1+ρ)*variance W μ + ρ^2 * variance Y μ := by
    have hu : (∫ z, ρ*|(R X z)^2-(R Y z)^2| ∂μ) ≤
        (∫ z, (1+ρ)*(R W z)^2 + ρ^2 * (R Y z)^2 ∂μ) := by
      refine integral_mono (((hi hx).sub (hi hy)).abs.const_mul _)
        (((hi hw).const_mul _).add ((hi hy).const_mul _)) ?_
      intro z
      have hw' : R W z = R X z - R Y z := by
        unfold R
        rw [hew]
        unfold W
        ring
      dsimp only
      rw [hw']
      exact point hρ
    rw [integral_add ((hi hw).const_mul _) ((hi hy).const_mul _)] at hu
    simp_rw [integral_const_mul] at hu
    rw [variance_eq_integral hx.aestronglyMeasurable.aemeasurable,
      variance_eq_integral hy.aestronglyMeasurable.aemeasurable,
      variance_eq_integral hw.aestronglyMeasurable.aemeasurable,
      ← integral_sub (hi hx) (hi hy)]
    exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hρ.le).trans hu
  have hw' : variance W μ ≤ ∫ z, (T z-c)^2 ∂μ := by
    refine (variance_le_expectation_sq hw.aestronglyMeasurable).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [he] with z hz
    change (X z-Y z-c)^2 = _
    rw [hz]
  exact le_of_mul_le_mul_left ((hk.trans (add_le_add
    (mul_le_mul_of_nonneg_left hw' (by positivity)) le_rfl)).trans hh) hρ

end Critical.Shield.Alarm.Mass
