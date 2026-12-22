import PaperAlignment.ShortAverage
import Critical.RecordStationary
import Critical.HeatInput

/-! No regularity is needed for the L¹ and L² test. The input u is the
unitary image f_w on the original unit torus. Thus ‖u‖₂=‖f‖₂ and
‖u‖₁=w²‖f‖₁. -/
noncomputable section
namespace Critical.ShortTest
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N B ξ a H w T : ℝ} (b : Record.Band φ W N B ξ a)

open PositiveEnd
attribute [local instance] Critical.fourier_separable

theorem band_short (hv : Evolution b) (hs : TerminalCovariant b)
    (run : b.layers.Prefix (sigma b) b.layers.k H)
    (hw : 0 < w) (u : UnitTorusL2) (h₂ : ‖u‖ ≤ T)
    (h₁ : (∫ x, ‖u x‖ ∂(volume : Measure UnitTorus)) ≤ T*w^2)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) (hl : ∀ x y, |f x-f y| ≤ |x-y|) :
    EntryError (normalProduct P) w u b.R (PositiveEnd.inverse b) f ≤
      1/w^2 * ((sigma b / Real.exp (6*N)^2 + sigma b / Real.exp (6*N)^2)*T^2 +
        (sigma b * (4 * Real.exp (2*ξ*N)) * (b.C * Real.exp (4*b.β*N)) + H +
         allowance b)*(T^2*w^4)) + B * Real.exp (-a*N) * 2 := by
  have hc (k : Grid 4) : ‖(torusOperatorFourierBasis 1).repr u k‖^2 ≤ T^2*w^4 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((HeatVectors.coeff_L1 u k).trans h₁) 2).trans_eq
      (by ring)
  let p := Translates.ofFourier u hw (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (sq_nonneg T) hc
  have hp : Continuous p.f := continuous_unitTorusTranslation u
  have hz : p.f 0 = u := by
    apply Lp.ext
    simpa using torusTranslationIsometry_coe 0 u
  let I := b.layers.start (sigma b) 0
  let D := b.layers.start (sigma b) b.layers.k
  let cost := fun ω => b.spec.dampingCost (sigma b) ω + nuc (I ω - D ω) + allowance b
  let μ := (normalProduct P : Measure (Ω × ℝ))
  have hi : Integrable (b.spec.dampingCost (sigma b)) μ := b.spec.dampingCost_integrable (sigma b)
  have path := b.path run
  have hj : Integrable (fun ω => nuc (I ω - D ω)) μ := path.integral_end
  have hc₀ : Integrable (fun ω => b.spec.dampingCost (sigma b) ω + nuc (I ω - D ω)) μ :=
    hi.add hj
  have hint : Integrable cost μ := hc₀.add (integrable_const _)
  have hc₁ : ∀ ω, 0 ≤ cost ω := fun ω =>
    add_nonneg (add_nonneg (b.spec.dampingCost_nonneg (Real.exp_pos _).le ω)
      (path.nuclear_end ω).nonneg) (allowance_nonneg b)
  have hc₂ : (∫ ω, cost ω ∂μ) ≤
      sigma b * (4 * Real.exp (2*ξ*N)) * (b.C * Real.exp (4*b.β*N)) + H + allowance b := by
    unfold cost
    rw [integral_add hc₀ (integrable_const _),integral_add hi hj,integral_const,
      measureReal_univ_eq_one,one_smul]
    exact add_le_add (add_le_add (b.spec.dampingCost_integral (Real.exp_pos _).le)
      path.tracecomp) le_rfl
  have hσ : 0 ≤ sigma b / Real.exp (6*N)^2 := div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have ho : ∀ ω ∉ b.spec.interpolated.excluded,
      NuclearTail (b.R ω - PositiveEnd.inverse b ω) (cost ω)
      (sigma b / Real.exp (6*N)^2 + sigma b / Real.exp (6*N)^2) := by
    intro ω hω
    have h₁ := (b.spec.damping hω (Real.exp_pos _).le (b.real ω hω)
      (b.damped (sigma b) run.pos ω hω)).some.tail
    have h₂ := (path.nuclear_end ω).tail
    have h₃ := (screen_end b hv ω).some.tail
    change NuclearTail (b.R ω-I ω) _ _ at h₁
    change NuclearTail (I ω-D ω) _ _ at h₂
    change NuclearTail (D ω-PositiveEnd.inverse b ω) _ _ at h₃
    simpa only [cost,sub_add_sub_cancel,add_zero] using (h₁.add h₂).add h₃
  have he : μ.real b.spec.interpolated.excluded ≤ B*Real.exp (-a*N) := by
    change (normalProduct b.spec.interpolated.p : Measure (Ω × ℝ)).real
      b.spec.interpolated.excluded ≤ _
    rw [Interpolated.excluded,Measure.real,measure_toMeasurable]
    exact b.spec.interpolated.bad_prob
  have ha := translated_short (normalProduct P) p b.R (PositiveEnd.inverse b)
    (p.measurable_eval hp b.measurable_R) (p.measurable_eval hp (PositiveEnd.measurable b))
    (b.stationary u w) (hs.stationary hv u w) b.spec.interpolated.excluded_measurable
    hc₁ hint (add_nonneg hσ hσ) ho f hf hl
  rw [hz] at ha
  exact ha.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc₂ (show 0 ≤ T^2*w^4 by positivity)))
      (show 0 ≤ 1/w^2 by positivity)) (mul_le_mul_of_nonneg_right he (by norm_num)))

end Critical.ShortTest
