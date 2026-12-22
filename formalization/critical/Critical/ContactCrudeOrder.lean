import Critical.ContactCrudeBound

/-! The fourth moment needed in the cluster argument follows from
the one-slot test by monotonicity on a probability space. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory
open scoped FixedMass ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {F : Ω → Edge → ℂ}
  {a C : ℝ} {μ : Measure Ω} {f : Ω → ℂ}

private theorem to_power {n : ℕ} (hn : 0 < n) (h : MemLp f (n:ℝ≥0∞) μ) :
    (eLpNorm f (n:ℝ≥0∞) μ).toReal ^ n = ∫ z, ‖f z‖^n ∂μ := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by positivity) (by simp)]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  have hi : 0 ≤ ∫ z, ‖f z‖^n ∂μ := integral_nonneg (fun _ => by positivity)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _),← Real.rpow_mul_natCast hi,
    inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),Real.rpow_one]

theorem fourth_of_point (ha : 0 ≤ a) (hs : StationaryField Q F)
    (hb : ∀ ω p, ‖F ω p‖ ≤ C)
    (hm : ∀ x, (∫ z, ‖F z (0,x)‖^58 ∂(Q : Measure Ω)) ≤ a^58) :
    FourthAt Q F a := by
  let μ := (Q : Measure Ω)
  have hc (p) (n : ℕ) : MemLp (fun z => F z p) (n:ℝ≥0∞) μ :=
    MemLp.of_bound (hs.measured p).aestronglyMeasurable C (.of_forall fun z => hb z p)
  refine ⟨fun p => (hc p 4).integrable_norm_pow (by decide),fun p => ?_⟩
  have hh := eLpNorm_le_eLpNorm_of_exponent_le
    (by norm_num : ((4:ℕ):ℝ≥0∞) ≤ ((58:ℕ):ℝ≥0∞)) (hc p 4).1
  have hm' := hm (p.2-p.1)
  rw [← uniform_moment hs p,← to_power (by decide : 0 < (58:ℕ)) (hc p 58)] at hm'
  have hu := le_of_pow_le_pow_left₀ (by decide : (58:ℕ) ≠ 0) ha hm'
  rw [← to_power (by decide : 0 < (4:ℕ)) (hc p 4)]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    ((ENNReal.toReal_mono (hc p 58).2.ne hh).trans hu) _

end Critical.Stay.Source.EndpointKernel
