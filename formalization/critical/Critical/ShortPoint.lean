import Critical.HeatInput

/-! A single tenth point moment gives an integrable common majorant
for all three terms of the local test. The spatial probability can
encode a summable deterministic weight on the rescaled torus. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory HeatVectors
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000

def multiplier : ℝ := max 1 (max (Real.exp 1*traceC) traceC)

theorem one_multiplier : 1 ≤ multiplier := le_max_left _ _

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {N K : ℝ}

/-- The size of the exceptional set is not used in the moment bound. -/
structure PointInput (μ : Measure Ω) (ν : Measure E) (N K : ℝ) where
  Z : Ω × E → ℝ
  measurable : Measurable Z
  L : ℝ
  moment : ∀ᵐ x ∂ν, Integrable (fun ω => Z (ω,x)^10) μ ∧
    (∫ ω, Z (ω,x)^10 ∂μ) ≤ L*N^(1/100:ℝ)
  budget : multiplier^5*(1+L) ≤ K

namespace PointInput
variable (h : PointInput μ ν N K)

def size (ω : Ω) : ℝ := ∫ x, h.Z (ω,x)^2 ∂ν
def F (ω : Ω) : ℝ := multiplier * max 1 (h.size ω)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem size_nonneg (ω : Ω) : 0 ≤ h.size ω := integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem size_le (ω : Ω) : max 1 (h.size ω) ≤ h.F ω :=
  le_mul_of_one_le_left (le_max_of_le_left zero_le_one) one_multiplier

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem one_F (ω : Ω) : 1 ≤ h.F ω := (le_max_left _ _).trans (h.size_le ω)

omit [IsProbabilityMeasure μ] in
theorem size_meas : Measurable h.size := (h.measurable.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure μ] in
theorem F_meas : Measurable h.F :=
  measurable_const.mul (measurable_const.max h.size_meas)

private theorem moment_int : Integrable (fun p => h.Z p ^ 10) (μ.prod ν) := by
  have hm := (h.measurable.pow_const 10).stronglyMeasurable
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨h.moment.mono fun _ hx => hx.1,?_⟩
  refine (integrable_const (h.L*N^(1/100:ℝ))).mono'
    hm.norm.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards [h.moment] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have he (r : ℝ) : ‖r^10‖ = r^10 := Real.norm_of_nonneg ((show Even 10 from ⟨5,rfl⟩).pow_nonneg r)
  simpa only [he] using hx.2

private theorem mean_bound :
    (∫ ω, ∫ x, h.Z (ω,x)^10 ∂ν ∂μ) ≤ h.L*N^(1/100:ℝ) := by
  rw [integral_integral_swap (f := fun ω x => h.Z (ω,x)^10) h.moment_int]
  exact (integral_mono_ae h.moment_int.integral_prod_right (integrable_const _)
    (h.moment.mono fun _ hx => hx.2)).trans_eq (by simp)

private theorem jensen :
    ∀ᵐ ω ∂μ, (max 1 (h.size ω))^5 ≤ 1 + ∫ x, h.Z (ω,x)^10 ∂ν := by
  filter_upwards [h.moment_int.prod_right_ae] with ω hi
  have h₅ : Integrable (fun x => (h.Z (ω,x)^2)^5) ν := by
    simp only [← pow_mul]; exact hi
  have h₂ : Integrable (fun x => h.Z (ω,x)^2) ν := by
    have hm : Measurable (fun x => h.Z (ω,x)^2) :=
      (h.measurable.comp (measurable_const.prodMk measurable_id)).pow_const 2
    refine ((integrable_const (1:ℝ)).add h₅).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change h.Z (ω,x)^2 ≤ 1 + (h.Z (ω,x)^2)^5
    rcases le_total (h.Z (ω,x)^2) 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (pow_nonneg (sq_nonneg _) _))
    · exact (le_self_pow₀ h (by decide : 5 ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  have hc : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t^5) := convexOn_pow 5
  have hj : h.size ω ^ 5 ≤ ∫ x, (h.Z (ω,x)^2)^5 ∂ν :=
    hc.map_integral_le (continuous_id.pow 5).continuousOn isClosed_Ici
      (.of_forall fun x => Set.mem_Ici.mpr (sq_nonneg (h.Z (ω,x)))) h₂ h₅
  simp only [← pow_mul] at hj
  rcases le_total (h.size ω) 1 with hs | hs
  · rw [max_eq_left hs,one_pow]
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => (show Even 10 from ⟨5,rfl⟩).pow_nonneg _))
  · rw [max_eq_right hs]
    exact hj.trans (le_add_of_nonneg_left zero_le_one)

theorem moment_F (hn : 1 ≤ N) : Integrable (fun ω => h.F ω^5) μ ∧
    (∫ ω, h.F ω^5 ∂μ) ≤ K*N^(1/100:ℝ) := by
  have hi : Integrable (fun ω => 1 + ∫ x, h.Z (ω,x)^10 ∂ν) μ :=
    (integrable_const (1:ℝ)).add h.moment_int.integral_prod_left
  have hh : ∀ᵐ ω ∂μ, h.F ω^5 ≤ multiplier^5 * (1 + ∫ x, h.Z (ω,x)^10 ∂ν) := by
    filter_upwards [h.jensen] with ω hω
    rw [F,mul_pow]
    exact mul_le_mul_of_nonneg_left hω (pow_nonneg (zero_le_one.trans one_multiplier) _)
  have hj : Integrable (fun ω => h.F ω^5) μ := by
    refine (hi.const_mul (multiplier^5)).mono' (h.F_meas.pow_const 5).aestronglyMeasurable ?_
    filter_upwards [hh] with ω hω
    rwa [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (h.one_F ω)) _)]
  refine ⟨hj,(integral_mono_ae hj (hi.const_mul _) hh).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) h.moment_int.integral_prod_left,
    integral_const,measureReal_univ_eq_one,one_smul]
  have ht := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/100)
  refine (mul_le_mul_of_nonneg_left (add_le_add ht h.mean_bound)
    (pow_nonneg (zero_le_one.trans one_multiplier) 5)).trans ?_
  exact (le_of_eq (by ring : _ = multiplier^5*(1+h.L)*N^(1/100:ℝ))).trans
    (mul_le_mul_of_nonneg_right h.budget (zero_le_one.trans ht))

end PointInput
end Critical.ShortTest
