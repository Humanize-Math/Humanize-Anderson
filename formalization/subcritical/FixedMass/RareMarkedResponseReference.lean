import FixedMass.RareMarkedMeanLimit
import FixedMass.PhysicalMarkedResponseReference

/-! The quantitative marked response estimate evaluated at the moving
relative clocks used in the rare subsequence. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped Topology FixedMass

noncomputable section
namespace FixedMass

def markedResponseReferenceProfile (strength t : ℝ) : ℝ :=
  (1-rgCoefficient*strength^2*t)^(-(1/4:ℝ))

theorem markedResponseReferenceProfile_continuousAt {strength t : ℝ}
    (ht : 0 < 1-rgCoefficient*strength^2*t) : ContinuousAt (markedResponseReferenceProfile strength) t := by
  let den (u : ℝ) := 1-rgCoefficient*strength^2*u
  have hD : Continuous den := continuous_const.sub (continuous_const.mul continuous_id)
  have hPos : ∀ᶠ u in 𝓝 t, 0 < den u := hD.continuousAt.tendsto.eventually (Ioi_mem_nhds ht)
  have hLog₀ : ContinuousAt Real.log (den t) := Real.continuousAt_log ht.ne'
  have hLog : ContinuousAt (Real.log ∘ den) t := hLog₀.comp hD.continuousAt
  have hMul : ContinuousAt (fun u => Real.log (den u)*(-(1/4:ℝ))) t := hLog.mul continuousAt_const
  have h : ContinuousAt (fun u => Real.exp (Real.log (den u)*(-(1/4:ℝ)))) t := Real.continuous_exp.continuousAt.comp hMul
  have hEq : markedResponseReferenceProfile strength =ᶠ[𝓝 t]
      fun u => Real.exp (Real.log (den u)*(-(1/4:ℝ))) := hPos.mono fun u hu => by
        change (den u)^(-(1/4:ℝ)) = _
        rw [Real.rpow_def_of_pos hu]
  exact h.congr hEq.symm

theorem markedResponseReference_eq_of_macroscopic_time {strength L s : ℝ} (hL : 0 < L) :
    (1-rgCoefficient*(strength/Real.sqrt L)^2*s)^(-(1/4:ℝ)) = markedResponseReferenceProfile strength (s/L) := by
  unfold markedResponseReferenceProfile
  rw [div_pow,Real.sq_sqrt hL.le]
  congr 1
  ring

theorem RareRayleighScales.tendsto_marked_response_of_reference_error (d : RareRayleighScales)
    (strength : ℝ) (L baseTime : ℕ → ℝ) (hL : Tendsto L atTop atTop) {t : ℝ}
    (hTime : Tendsto baseTime atTop (𝓝 t)) (hDen : 0 < 1-rgCoefficient*strength^2*t)
    (j : ℕ × ℕ → ℝ)
    (hError : Tendsto (fun p : ℕ × ℕ => j p-markedResponseReferenceProfile strength
      (baseTime p.2+Real.log (Real.sqrt (d.s p.1 p.2))/L p.2)) rareIteratedLimit (𝓝 0)) :
    Tendsto j rareIteratedLimit (𝓝 (markedResponseReferenceProfile strength t)) := by
  have hRef := d.tendsto_marked_scalar_profile_at_relative_scale L hL baseTime hTime
    (markedResponseReferenceProfile strength) (markedResponseReferenceProfile_continuousAt hDen)
  have h := hError.add hRef
  rw [zero_add] at h
  refine h.congr' (.of_forall fun p => ?_)
  exact sub_add_cancel _ _

end FixedMass
