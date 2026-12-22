import PaperAlignment.SingleOrders
import PaperAlignment.SingleReadout

/-! Part II, §19. The dyadic estimates in (massone) and (singlerate)
are sufficient, separately for each pair of parameters. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
attribute [local instance] Critical.fourier_separable

theorem dyadic_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k => scale k ^ (-a)) := by
  have hr : (2 : ℝ)^(-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ha)
  refine (summable_geometric_of_lt_one (by positivity) hr).congr fun k => ?_
  rw [scale, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm,
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]

def deviation (μ : Law) (J : Fourier → ℝ) :=
  ∫ x, |J x - ∫ y, J y ∂(μ : Measure Fourier)| ∂(μ : Measure Fourier)

def clipped (μ : Law) (T : Fourier → ℝ) (θ : ℝ) :=
  ∫ x, min 1 |T x - θ| ∂(μ : Measure Fourier)

def MassRate (μ : Law) (j : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in atTop,
    deviation μ (massReadout j k) ≤ C * scale k ^ (-(1/4:ℝ))

def ThetaRate (μ : Law) (T : ℕ → Fourier → ℝ) (θ : ℝ) : Prop :=
  ∃ C δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ᶠ k in atTop, clipped μ (T k) θ ≤
    C * ((scale k)⁻¹ + scale k ^ (-δ) + scale k ^ (-η))

def Difference (ν : ℝ → ℝ → Law) (θ m : ℝ) (j : ℕ) : Prop :=
  Tendsto (fun k => (∫ x, massReadout j k x ∂(ν θ m : Measure Fourier)) -
      calibration ν massReadout j k θ) atTop (𝓝 m)

theorem MassRate.summable {μ : Law} {j : ℕ} (h : MassRate μ j) :
    Summable (fun k => deviation μ (massReadout j k)) := by
  obtain ⟨C,hC⟩ := h
  refine Summable.of_norm_bounded_eventually_nat _
    ((dyadic_summable (show (0:ℝ) < 1/4 by norm_num)).mul_left C) ?_
  filter_upwards [hC] with k hk
  have hp : 0 ≤ deviation μ (massReadout j k) := integral_nonneg fun _ => abs_nonneg _
  rwa [Real.norm_of_nonneg hp]

theorem ThetaRate.summable {μ : Law} {T : ℕ → Fourier → ℝ} {θ : ℝ} (h : ThetaRate μ T θ) :
    Summable (fun k => clipped μ (T k) θ) := by
  obtain ⟨C,δ,η,hδ,hη,hC⟩ := h
  have hi : Summable (fun k => (scale k)⁻¹) := by
    simpa only [Real.rpow_neg_one] using dyadic_summable (show (0:ℝ) < 1 by norm_num)
  refine Summable.of_norm_bounded_eventually_nat _
    (((hi.add (dyadic_summable hδ)).add (dyadic_summable hη)).mul_left C) ?_
  filter_upwards [hC] with k hk
  have hp : 0 ≤ clipped μ (T k) θ := integral_nonneg fun _ => le_min zero_le_one (abs_nonneg _)
  rwa [Real.norm_of_nonneg hp]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {shift : ℝ → ℝ} {ν : ℝ → ℝ → Law} {T : ℕ → ℕ → Fourier → ℝ}

/-- The rates may have different thresholds and constants for different
parameter pairs, and for each admissible member of the countable list. -/
theorem kernel_recovery_of_rates (hf : ∀ θ, KernelFamily φ W (shift θ) (ν θ))
    (ht : ∀ j k, Measurable (T j k))
    (hb : ∀ j k, Measurable (calibration ν massReadout j k))
    (hc : ∀ θ m, ∀ᶠ j in atTop, ThetaRate (ν θ m) (T j) θ)
    (hm : ∀ θ m, ∀ᶠ j in atTop, MassRate (ν θ m) j)
    (hd : ∀ θ m, ∀ᶠ j in atTop, Difference ν θ m j) :
    KernelRecovers ν (decode ν T massReadout) := by
  apply kernel_recovery hf ht (fun j k => (massReadout_continuous j k).measurable) hb
  intro θ m
  filter_upwards [hc θ m,hm θ m,hd θ m] with j hc' hm' hd'
  exact ⟨hc'.summable,massReadout_integrable _ j,hm'.summable,hd'⟩

end Critical.Single
