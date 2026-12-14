import FixedMass.ScreeningRayleigh
import PAM4D.TorusHeatMultiplier
import PAM4D.UVContinuousCoefficient
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Actual heat-smoothed kernels of the bounded effective operators in
v9, §3.1, with their physical (L^2) realization. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

variable {L : ℝ} [Fact (0 < L)]

def physicalHeatKernelContinuous (t : ℝ) (ht : 0 < t) : C(PAMTorus L × PAMTorus L, ℂ) :=
  ⟨torusHeatKernel L t,
    Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous ht).comp (continuous_fst.sub continuous_snd))⟩

def physicalHeatVector {t : ℝ} (ht : 0 < t) (x : PAMTorus L) : PhysicalTorusL2 L :=
  torusInitialDataL2 ((physicalHeatKernelContinuous t ht).curry x)

theorem continuous_physicalHeatVector {t : ℝ} (ht : 0 < t) :
    Continuous (physicalHeatVector (L := L) ht) :=
  (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (PAMTorus L)) ℂ).continuous.comp
    ((physicalHeatKernelContinuous t ht).curry.continuous)

theorem eventuallyEq_physicalHeatVector {t : ℝ} (ht : 0 < t) (x : PAMTorus L) :
    ⇑(physicalHeatVector ht x) =ᵐ[(volume : Measure (PAMTorus L))] fun y ↦ torusHeatKernel L t (x, y) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure (PAMTorus L)) ((physicalHeatKernelContinuous t ht).curry x)

theorem physicalHeat_apply_eventuallyEq_inner {t : ℝ} (ht : 0 < t) (f : PhysicalTorusL2 L) :
    ⇑(torusFourierHeat t ht.le f) =ᵐ[(volume : Measure (PAMTorus L))] fun x ↦ ⟪physicalHeatVector ht x, f⟫_ℂ := by
  rw [← torusHeatIntegralOperator_eq_fourier t ht]
  refine (torusHeatIntegralOperator_coe t ht f).trans (Eventually.of_forall fun x ↦ ?_)
  change (∫ y, torusHeatKernel L t (x, y) * f y) = ⟪physicalHeatVector ht x, f⟫_ℂ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eventuallyEq_physicalHeatVector ht x] with y hy
  rw [hy, RCLike.inner_apply]
  change _ = _ * star (torusHeatKernel L t (x, y))
  simp [torusHeatKernel, mul_comm, Complex.conj_ofReal]

theorem torusFourierHeat_inner_symmetric {t : ℝ} (ht : 0 ≤ t) (f g : PhysicalTorusL2 L) :
    ⟪torusFourierHeat t ht f, g⟫_ℂ = ⟪f, torusFourierHeat t ht g⟫_ℂ := by
  let e := (torusOperatorFourierBasis L).repr
  rw [← e.inner_map_map (torusFourierHeat t ht f) g, ← e.inner_map_map f (torusFourierHeat t ht g),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  change ⟪(torusOperatorFourierBasis L).repr (torusFourierHeat t ht f) k, e g k⟫_ℂ =
    ⟪e f k, (torusOperatorFourierBasis L).repr (torusFourierHeat t ht g) k⟫_ℂ
  rw [torusFourierHeat_repr, torusFourierHeat_repr]
  have hReal : torusHeatSymbol L t k = (Real.exp (-t * squareSum (periodicFrequency L k)) : ℂ) := by
    rw [torusHeatSymbol, Complex.ofReal_exp]
    push_cast
    rw [neg_mul]
  rw [hReal]
  simp only [e, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

def physicalHeatSmoothedKernel {t : ℝ} (ht : 0 < t) (V : PhysicalTorusOperator L)
    (z : PAMTorus L × PAMTorus L) : ℂ :=
  ⟪physicalHeatVector ht z.1, V (physicalHeatVector ht z.2)⟫_ℂ

theorem continuous_physicalHeatSmoothedKernel {t : ℝ} (ht : 0 < t) (V : PhysicalTorusOperator L) :
    Continuous (physicalHeatSmoothedKernel ht V) :=
  ((continuous_physicalHeatVector ht).comp continuous_fst).inner
    (V.continuous.comp ((continuous_physicalHeatVector ht).comp continuous_snd))

theorem physicalHeatSmoothedKernel_integral_apply {t : ℝ} (ht : 0 < t) (V : PhysicalTorusOperator L)
    (f : PhysicalTorusL2 L) (x : PAMTorus L) :
    (∫ y, physicalHeatSmoothedKernel ht V (x, y) * f y) =
      ⟪physicalHeatVector ht x, V (torusFourierHeat t ht.le f)⟫_ℂ := by
  let p := physicalHeatVector ht x
  let A : PhysicalTorusOperator L := torusFourierHeat t ht.le
  let h := V.adjoint p
  calc
    _ = ⟪A h, f⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [physicalHeat_apply_eventuallyEq_inner ht h] with y hy
      change ⟪p, V (physicalHeatVector ht y)⟫_ℂ * f y = ⟪A h y, f y⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left, hy, RCLike.inner_apply]
      change ⟪h, physicalHeatVector ht y⟫_ℂ * f y = f y * (starRingEnd ℂ) ⟪physicalHeatVector ht y, h⟫_ℂ
      rw [inner_conj_symm, mul_comm]
    _ = _ := by
      rw [torusFourierHeat_inner_symmetric, ContinuousLinearMap.adjoint_inner_left]

theorem physicalHeatSmoothedKernel_is_integral_kernel {t : ℝ} (ht : 0 < t) (V : PhysicalTorusOperator L)
    (f : PhysicalTorusL2 L) :
    (fun x ↦ ∫ y, physicalHeatSmoothedKernel ht V (x, y) * f y) =ᵐ[(volume : Measure (PAMTorus L))]
      ⇑(torusFourierHeat t ht.le (V (torusFourierHeat t ht.le f))) := by
  have h : (fun x ↦ ∫ y, physicalHeatSmoothedKernel ht V (x, y) * f y) =ᵐ[(volume : Measure (PAMTorus L))]
      fun x ↦ ⟪physicalHeatVector ht x, V (torusFourierHeat t ht.le f)⟫_ℂ :=
    Eventually.of_forall fun x ↦ physicalHeatSmoothedKernel_integral_apply ht V f x
  exact h.trans (physicalHeat_apply_eventuallyEq_inner ht _).symm

theorem physicalHeatVector_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : PAMTorus L) :
    torusFourierHeat s hs.le (physicalHeatVector ht x) = physicalHeatVector (add_pos hs ht) x := by
  rw [← torusHeatIntegralOperator_eq_fourier s hs]
  apply Lp.ext
  filter_upwards [torusHeatIntegralOperator_coe s hs (physicalHeatVector ht x),
    eventuallyEq_physicalHeatVector (add_pos hs ht) x] with y hy hxy
  rw [hy, hxy]
  have hKernel (a : ℝ) (u v : PAMTorus L) : torusHeatKernel L a (u, v) = torusHeatKernel L a (v, u) := by
    change (↑(compactTorusHeat4 L a (u - v)) : ℂ) = ↑(compactTorusHeat4 L a (v - u))
    rw [show v - u = -(u - v) by abel, compactTorusHeat4_even]
  calc
    _ = ∫ z, (compactTorusHeat4 L s (y - z) : ℂ) * (compactTorusHeat4 L t (z - x) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [eventuallyEq_physicalHeatVector ht x] with z hz
      change torusHeatKernel L s (y, z) * physicalHeatVector ht x z = _
      rw [hz, hKernel t x z]
      rfl
    _ = _ := by
      have h := compactTorusHeat4_semigroup L hs ht y x
      have hz := congrArg Complex.ofReal h
      rw [← integral_complex_ofReal] at hz
      rw [hKernel (s + t) x y]
      simpa only [Complex.ofReal_mul] using hz

theorem physicalHeatSmoothedKernel_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : PhysicalTorusOperator L) (x y : PAMTorus L) :
    physicalHeatSmoothedKernel (add_pos hs ht) V (x, y) =
      physicalHeatSmoothedKernel ht (torusFourierHeat s hs.le * V * torusFourierHeat s hs.le) (x, y) := by
  simp only [physicalHeatSmoothedKernel, ← physicalHeatVector_add hs ht,
    ContinuousLinearMap.mul_apply, torusFourierHeat_inner_symmetric hs.le]

end FixedMass
