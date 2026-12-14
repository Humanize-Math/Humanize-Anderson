import FixedMass.RelativeKernelConvolutionAlgebra

/-! A stationary mean pair joined by an internal connector is an
ordinary convolution in the single relative endpoint coordinate. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def meanRelativeKernel (F : UnitTorus × UnitTorus → ℂ) (z : Fin 1 → UnitTorus) : ℂ :=
  F (0,z 0)

set_option maxHeartbeats 850000 in
theorem stationaryMeanConnector_eq_relativeKernelConvolution (A B : UnitTorus × UnitTorus → ℂ)
    (H : UnitTorus → ℂ) (hA : Continuous A) (hB : Continuous B) (hH : Continuous H)
    (hBS : ∀ a z, B (a+z.1,a+z.2) = B z) (hHE : ∀ z, H (-z) = H z)
    (y : Fin 1 → UnitTorus) :
    (∫ z : UnitTorus × UnitTorus,A (0,z.1)*H (z.1-z.2)*B (z.2,y 0)
      ∂(volume : Measure UnitTorus).prod volume) =
      relativeKernelConvolution (relativeKernelConvolution (meanRelativeKernel A) (fun z ↦ H (z 0)))
        (meanRelativeKernel B) y := by
  let T := UnitTorus
  let Z := Fin 1 → T
  let ν : Measure T := volume
  let e := MeasurableEquiv.funUnique (Fin 1) T
  have he : MeasurePreserving e (volume : Measure Z) ν := measurePreserving_funUnique ν (Fin 1)
  let A' := meanRelativeKernel A
  let B' := meanRelativeKernel B
  let H' (z : Z) := H (z 0)
  let J (z : T × T) := A (0,z.1)*H (z.1-z.2)*B (z.2,y 0)
  have hJ : Continuous J := (((hA.comp (continuous_const.prodMk continuous_fst)).mul
    (hH.comp (continuous_fst.sub continuous_snd)))).mul (hB.comp (continuous_snd.prodMk continuous_const))
  have hI : Integrable J (ν.prod ν) := hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBS' (v : T) : B (v,y 0) = B (0,y 0-v) := by
    have h := hBS (-v) (v,y 0)
    change B (-v+v,-v+y 0) = B (v,y 0) at h
    rw [neg_add_cancel,show -v+y 0 = y 0-v by abel] at h
    exact h.symm
  have hSlice (v : Z) : (∫ u : T,J (u,e v) ∂ν) =
      B' (y-v)*relativeKernelConvolution H' A' v := by
    rw [← he.integral_comp' (fun u : T ↦ J (u,e v))]
    change (∫ u : Z, A (0,u 0)*H (u 0-v 0)*B (v 0,y 0)) = _
    have hEq (u : Z) : A (0,u 0)*H (u 0-v 0)*B (v 0,y 0) =
        B' (y-v)*(H' (v-u)*A' u) := by
      rw [hBS']
      change A (0,u 0)*H (u 0-v 0)*B (0,y 0-v 0) =
        B (0,y 0-v 0)*(H (v 0-u 0)*A (0,u 0))
      rw [← neg_sub (v 0) (u 0),hHE]
      ring
    simp_rw [hEq,integral_const_mul,relativeKernelConvolution]
    rfl
  change (∫ z,J z ∂ν.prod ν) = _
  rw [integral_prod _ hI,integral_integral_swap hI,← he.integral_comp' (fun v ↦ ∫ u,J (u,v) ∂ν)]
  simp_rw [hSlice]
  change relativeKernelConvolution B' (relativeKernelConvolution H' A') y =
    relativeKernelConvolution (relativeKernelConvolution A' H') B' y
  rw [relativeKernelConvolution_comm H' A',
    relativeKernelConvolution_comm B' (relativeKernelConvolution A' H')]

end FixedMass
