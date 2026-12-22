import Critical.OuterChaosRep

/-!
# Multiplication by a real Gaussian observation on second chaos

After isolating one coordinate, finite-dimensional orthogonality turns
the common law into a product measure. The scalar sixth-moment estimate
applies on every fiber. No lower bound on the variance is needed.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (v : RealTorusL2) {Y : Ω → ℂ}

private theorem fourth_iff (hY : Measurable Y) :
    Integrable (fun x => ‖Y x‖^4) (P : Measure Ω) ↔ MemLp Y 4 (P : Measure Ω) := by
  have he (r : ℝ) : r^(4:ℝ) = r^4 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast r 4
  simpa [he] using integrable_norm_rpow_iff (μ := (P : Measure Ω)) hY.aestronglyMeasurable
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)

theorem chaos_four (hy : Y ∈ chaos W) : MemLp Y 4 (P : Measure Ω) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    change ChaosTerm W y at hy
    apply (fourth_iff (chaos_measurable W (Submodule.subset_span hy))).mp
    cases hy with
    | constant => exact integrable_const _
    | linear f =>
      simpa only [Complex.norm_real,Real.norm_eq_abs] using
        whiteNoise_terminal_abs_moment_integrable W f 4
    | pair f g =>
      have hm := (chaos_measurable W (chaos_pair W f g)).norm.pow_const (4:ℕ)
      refine ((whiteNoise_terminal_abs_moment_integrable W f 8).add
        (whiteNoise_terminal_abs_moment_integrable W g 8)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards with x
      change ‖‖(W.evaluate f x:ℂ)*(W.evaluate g x:ℂ)‖^4‖ ≤
        |W.evaluate f x| ^ 8 + |W.evaluate g x| ^ 8
      rw [Real.norm_of_nonneg (by positivity),norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,mul_pow]
      nlinarith only [sq_nonneg (|W.evaluate f x| ^ 4 - |W.evaluate g x| ^ 4),
        sq_nonneg (|W.evaluate f x| ^ 4 + |W.evaluate g x| ^ 4)]
  | zero => exact MemLp.zero
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul z _ _ h => exact h.const_smul z

theorem chaos_two (hy : Y ∈ chaos W) :
    Integrable (fun x => ‖Y x‖^2) (P : Measure Ω) :=
  ((chaos_four W hy).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)).integrable_norm_pow
    (p := 2) (by decide)

theorem chaos_integrable (hy : Y ∈ chaos W) :
    Integrable (fun x => W.evaluate v x ^ 2 * ‖Y x‖^2) (P : Measure Ω) := by
  have h₁ : MemLp (fun x => W.evaluate v x ^ 2) 2 (P : Measure Ω) := by
    refine (memLp_two_iff_integrable_sq
      ((W.measurable_evaluate v).pow_const 2).aestronglyMeasurable).mpr ?_
    simpa only [pow_mul,sq_abs] using W.integrable_even_abs v 2
  have h₂ : MemLp (fun x => ‖Y x‖^2) 2 (P : Measure Ω) := by
    refine (memLp_two_iff_integrable_sq
      ((chaos_measurable W hy).norm.pow_const 2).aestronglyMeasurable).mpr ?_
    simpa only [← pow_mul,show 2*2=4 by decide] using
      (fourth_iff (chaos_measurable W hy)).mpr (chaos_four W hy)
  exact h₁.integrable_mul h₂

theorem chaos_bound (hy : Y ∈ chaos W) :
    (∫ x, W.evaluate v x ^ 2 * ‖Y x‖^2 ∂(P : Measure Ω)) ≤
      6 * (∫ x, W.evaluate v x ^ 2 ∂(P : Measure Ω)) * (∫ x, ‖Y x‖^2 ∂(P : Measure Ω)) := by
  obtain ⟨I,hI,f,F,hf,hF,hq,he⟩ := Chaos.represent W v hy
  letI : Fintype I := hI
  let A (x : Ω) (j : I) := W.evaluate (f j) x
  let T (x : Ω) := (A x,W.evaluate v x)
  let μ := (P : Measure Ω).map A
  let ν := (P : Measure Ω).map (W.evaluate v)
  let U (p : (I → ℝ) × ℝ) := ‖F p‖^2
  let V (p : (I → ℝ) × ℝ) := p.2^2 * U p
  let D := 6 * (∫ x, W.evaluate v x ^ 2 ∂(P : Measure Ω))
  have ha : Measurable A := measurable_pi_lambda _ fun j => W.measurable_evaluate (f j)
  have ht : Measurable T := ha.prodMk (W.measurable_evaluate v)
  have hu : Continuous U := hF.norm.pow 2
  have hv : Continuous V := (continuous_snd.pow 2).mul hu
  have hl : (P : Measure Ω).map T = μ.prod ν := whiteNoise_orthogonal_finite_prod W f v hf
  have eu : (fun x => ‖Y x‖^2) =ᵐ[(P : Measure Ω)] U ∘ T := by
    filter_upwards [he] with x hx
    exact congrArg (fun z : ℂ => ‖z‖^2) hx
  have ev : (fun x => W.evaluate v x^2 * ‖Y x‖^2) =ᵐ[(P : Measure Ω)] V ∘ T := by
    filter_upwards [eu] with x hx
    exact congrArg (W.evaluate v x^2 * ·) hx
  have iu : Integrable U (μ.prod ν) := by
    rw [← hl,integrable_map_measure hu.aestronglyMeasurable ht.aemeasurable]
    exact (chaos_two W hy).congr eu
  have iv : Integrable V (μ.prod ν) := by
    rw [← hl,integrable_map_measure hv.aestronglyMeasurable ht.aemeasurable]
    exact (chaos_integrable W v hy).congr ev
  have eqU : (∫ x, ‖Y x‖^2 ∂(P : Measure Ω)) = ∫ y, ∫ t, U (y,t) ∂ν ∂μ := by
    rw [integral_congr_ae eu,← integral_prod _ iu,← hl,
      integral_map ht.aemeasurable hu.aestronglyMeasurable]
    rfl
  have eqV : (∫ x, W.evaluate v x ^ 2 * ‖Y x‖^2 ∂(P : Measure Ω)) =
      ∫ y, ∫ t, V (y,t) ∂ν ∂μ := by
    rw [integral_congr_ae ev,← integral_prod _ iv,← hl,
      integral_map ht.aemeasurable hv.aestronglyMeasurable]
    rfl
  rw [eqU,eqV,← integral_const_mul]
  refine integral_mono iv.integral_prod_left (iu.integral_prod_left.const_mul D) ?_
  intro y
  obtain ⟨a,b,c,hq⟩ := hq y
  have hu' : Continuous (fun t => U (y,t)) := hu.comp (continuous_const.prodMk continuous_id)
  have hv' : Continuous (fun t => V (y,t)) := hv.comp (continuous_const.prodMk continuous_id)
  change (∫ t, V (y,t) ∂ν) ≤ D * (∫ t, U (y,t) ∂ν)
  unfold ν
  rw [integral_map (W.measurable_evaluate v).aemeasurable hv'.aestronglyMeasurable,
    integral_map (W.measurable_evaluate v).aemeasurable hu'.aestronglyMeasurable]
  simp only [V,U,hq]
  exact Chaos.scalar W v a b c

end Critical.Trajectory.FirstContact.Outer
