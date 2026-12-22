import PaperAlignment.WaveAverageRaw

/-! Exact Fourier identity for the physical kernel. The two inverse
short-time Green symbols cancel before the pairing is bounded. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)

namespace Width
variable {y} (w : Width y)



private theorem eigen {T : Op} {a : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (k : Grid 4) :
    T (torusOperatorMode 1 k) = (a k : ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [ht,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = k
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]


private theorem pairing {T : Op} {a : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (A : UnitTorusOperator) (p q : Grid 4) :
    torusOperatorKernelCoeff (T*A*T) p q =
      (a p : ℂ) * ((a q:ℂ) * torusOperatorKernelCoeff A p q) := by
  have he (f : UnitTorusL2) :
      ⟪torusOperatorMode 1 p,T f⟫_ℂ = (a p:ℂ) * ⟪torusOperatorMode 1 p,f⟫_ℂ := by
    simpa only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] using ht f p
  change ⟪torusOperatorMode 1 p,T (A (T (torusOperatorMode 1 q)))⟫_ℂ = _
  rw [he,eigen ht,map_smul,inner_smul_right]
  rfl


theorem response (ω : Ω) (p q : Grid 4) :
    torusOperatorKernelCoeff (-y.unsmoothed.V ω) p q =
    (cutoffGreenSymbol y.S (y.a.ω p):ℂ) * ((cutoffGreenSymbol y.S (y.a.ω q):ℂ) *
      torusOperatorKernelCoeff (y.field ω) p q) := by
  have he : y.G ω - y.a.shortGreen y.s =
      y.a.shortGreen y.s * y.field ω * y.a.shortGreen y.s :=
    screened_expansion y.frozen_free (y.inverse ω) (y.screened_add ω)
  rw [show -y.unsmoothed.V ω = y.G ω - y.a.shortGreen y.s by
    change -(-(y.G ω - y.a.shortGreen y.s)) = _; rw [neg_neg],he]
  exact pairing (a:=fun k => cutoffGreenSymbol y.S (y.a.ω k))
    (by intros; rw [shortGreen,torusFourierMultiplier_repr] <;> rfl) _ _ _

theorem symbol_real (p : Grid 4) :
    conj (torusHeatSymbol 1 w.strip p) = torusHeatSymbol 1 w.strip p := by
  have he : torusHeatSymbol 1 w.strip p = (Real.exp (-w.strip*frequency p) : ℂ) := by
    rw [torusHeatSymbol,Complex.ofReal_exp]
    change Complex.exp _ = Complex.exp (↑(-w.strip*squareSum (periodicFrequency 1 p)))
    push_cast
    rw [neg_mul]
  rw [he,Complex.conj_ofReal]

theorem raw_fourier (ω : Ω) (p q : Grid 4) :
    (∫ z, (conj (mode p z.1)*mode q z.2)*w.raw ω z ∂νₑ) =
      (w.multiplier p:ℂ) * (w.multiplier q:ℂ) * torusOperatorKernelCoeff (y.field ω) p q := by
  unfold mode raw endpointVolume
  rw [integral_physicalHeatSmoothedKernel_modePairing,w.symbol_real,core,
    pairing (a:=w.quotient) (by intros; rw [split,torusFourierMultiplier_repr]) _ p q,
    response,← w.split_identity p,← w.split_identity q]
  ring

theorem raw_constant (ω : Ω) (p : Grid 4) :
    (∫ z, conj (mode p z.1)*w.raw ω z ∂νₑ) =
      (w.multiplier p:ℂ)*⟪torusOperatorMode 1 p,y.field ω zeroMode⟫_ℂ := by
  have hh (x : UnitTorus) : mode 0 x = 1 := by simp [mode,torusOperatorModeFn]
  simpa only [hh,w.multiplier_zero,Complex.ofReal_one,mul_one] using w.raw_fourier ω p 0
end Width

end Kernel
end Critical.Waves
end
