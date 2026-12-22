import Critical.AnnulusAverage
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.FactorsThrough

noncomputable section
namespace Critical.Tangent.Motion
open Set MeasureTheory Filter
open scoped InnerProductSpace
set_option maxHeartbeats 260000

variable {Z Γ I H : Type} {m : MeasurableSpace Z} [m₀ : MeasurableSpace Z] [MeasurableSpace Γ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure Z} [IsFiniteMeasure μ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {b : Motion Z Γ I H}

omit [CompleteSpace H] [IsFiniteMeasure μ] in
private theorem product_inner (g : Lp H 2 μ) (d : b.Charts μ ρ) :
    Integrable (fun p : Z × Γ => ⟪g p.1,b.raw p.2 p.1⟫_ℝ) (μ.prod ρ) := by
  let f (p : Z × Γ) := g p.1
  let u (p : Z × Γ) := b.raw p.2 p.1
  have hf : MemLp f 2 (μ.prod ρ) := by
    refine (memLp_two_iff_integrable_sq_norm
      ((Lp.stronglyMeasurable g).comp_measurable measurable_fst).aestronglyMeasurable).mpr ?_
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
    simpa only [mul_one] using hi.mul_prod (integrable_const (1:ℝ) (μ:=ρ))
  have hu : MemLp u 2 (μ.prod ρ) := d.aggregate
  refine (L2.integrable_inner (𝕜:=ℝ) (hf.toLp f) (hu.toLp u)).congr ?_
  filter_upwards [hf.coeFn_toLp,hu.coeFn_toLp] with p hp hp'
  exact congrArg₂ (fun v w : H => ⟪v,w⟫_ℝ) hp hp'

theorem Charts.average_inner (d : b.Charts μ ρ) (g : Lp H 2 μ) :
    (∫ z, ⟪g z,b.average ρ z⟫_ℝ ∂μ) =
      ∫ t, ∫ z, ⟪g z,b.raw t z⟫_ℝ ∂μ ∂ρ := by
  rw [← integral_integral_swap (product_inner g d)]
  refine integral_congr_ae ?_
  filter_upwards [(d.aggregate.integrable (by norm_num)).prod_right_ae] with z hz
  exact (integral_inner hz (g z)).symm

theorem Charts.average_info (d : b.Charts μ ρ) (hm : m ≤ m₀)
    (h : ∀ᵐ t ∂ρ, AEStronglyMeasurable[m] (b.raw t) μ) :
    AEStronglyMeasurable[m] (b.average ρ) μ := by
  have ha : MemLp (b.average ρ) 2 μ :=
    (memLp_two_iff_integrable_sq_norm d.measured.integral_prod_right').mpr d.norm_average.1
  let v := ha.toLp (b.average ρ)
  have he (g : Lp H 2 μ) : ⟪g,v⟫_ℝ = ∫ t, ∫ z, ⟪g z,b.raw t z⟫_ℝ ∂μ ∂ρ := by
    rw [L2.inner_def,← d.average_inner]
    exact integral_congr_ae (ha.coeFn_toLp.mono fun z hz => congrArg (fun w : H => ⟪g z,w⟫_ℝ) hz)
  have hp : (condExpL2 H ℝ hm v : Lp H 2 μ) = v := by
    refine ext_inner_left ℝ fun g => ?_
    rw [← inner_condExpL2_left_eq_right hm,he,he]
    refine integral_congr_ae ?_
    filter_upwards [h,d.square.prod_left_ae] with t ht hs
    have hu : MemLp (b.raw t) 2 μ :=
      (memLp_two_iff_integrable_sq_norm (ht.mono hm)).mpr hs
    have h₀ (f : Lp H 2 μ) :
        (∫ z, ⟪f z,b.raw t z⟫_ℝ ∂μ) = ⟪f,hu.toLp (b.raw t)⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hu.coeFn_toLp.mono fun z hz => congrArg (fun w : H => ⟪f z,w⟫_ℝ) hz.symm)
    rw [h₀,h₀]
    exact inner_condExpL2_eq_inner_fun hm _ _ (ht.congr hu.coeFn_toLp.symm)
  have hh : AEStronglyMeasurable[m] (condExpL2 H ℝ hm v : Lp H 2 μ) μ :=
    aestronglyMeasurable_condExpL2 hm v
  rw [hp] at hh
  exact hh.congr ha.coeFn_toLp

end Critical.Tangent.Motion
