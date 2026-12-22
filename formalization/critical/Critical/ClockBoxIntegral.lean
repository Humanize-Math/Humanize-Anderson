import Critical.ClockBoxQuadrature

/-! Integrating both time fractions before taking the outer Fourier trace. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix
set_option maxHeartbeats 260000

variable {G : KineticMatrix} {t v d : ℝ}


namespace BoxSum
open Twist
variable {a b c e u w : ℝ}



theorem integrated (r : Rule G t d) {k : Grid 4} {f g : Grid 4 → Grid 4}
    (hf : Mix k f a b) (hg : Mix k g c e) (hb : b^2 ≤ 1) (he : e^2 ≤ 1) :
    Approx (wt G t) (fun l => gauss G t 1 l * (heatLeg G t (f l) * heatLeg G t (g l)))
      (κ*entryRaw G k a b c e t) (4000*d^2) := by
  let F (l : Grid 4) (u w : ℝ) := gauss G t 1 l * gauss G t u (f l) * gauss G t w (g l)
  let H (u w : ℝ) := κ*((1/(pivot b e u w)^2)*eRaw G k (ratio a b c e u w) t)
  have hc (l : Grid 4) : Continuous (Function.uncurry (F l)) := by
    unfold Function.uncurry F gauss; fun_prop
  have hd : Continuous (Function.uncurry H) := by
    have h₀ (u w : ℝ) : pivot b e u w ≠ 0 := (zero_lt_one.trans_le (pivot_ge b e u w)).ne'
    have hx : Continuous (fun p : ℝ × ℝ => pivot b e p.1 p.2) := by unfold pivot; fun_prop
    have ho : Continuous (fun p : ℝ × ℝ => outer a b c e p.1 p.2) := by unfold outer; fun_prop
    unfold Function.uncurry H eRaw ratio
    fun_prop (disch := intros; first | exact h₀ _ _ | exact pow_ne_zero _ (h₀ _ _))
  have hi (l : Grid 4) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |∫ w in (0:ℝ)..1, F l u w| ≤ gauss G t 1 l := by
    have h (w : ℝ) (hw : w ∈ Set.uIoc (0:ℝ) 1) : ‖F l u w‖ ≤ gauss G t 1 l := by
      rw [uIoc_of_le zero_le_one] at hw
      rw [Real.norm_eq_abs]
      exact price r hu.1 hw.1.le _ _ _
    simpa only [Real.norm_eq_abs, sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const h
  have hh (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      Approx (wt G t) (fun l => ∫ w in (0:ℝ)..1, F l u w)
        (∫ w in (0:ℝ)..1, H u w) (4000*d^2) := by
    have h : Continuous (fun w : ℝ => (u,w)) := continuous_const.prodMk continuous_id'
    have hc₀ (l : Grid 4) : Continuous (F l u) := by
      simpa only [Function.comp_def,Function.uncurry] using (hc l).comp h
    have hd₀ : Continuous (H u) := by
      simpa only [Function.comp_def,Function.uncurry] using hd.comp h
    have hs := Approx.integral (f:=fun l w => F l u w) (g:=H u) zero_le_one
      hc₀ hd₀.continuousOn r.ordinary.summable
      (fun l w hw => price r hu.1 hw.1 (f l) (g l) l) (fun _ hw => quadrature r hf hg hb he hu hw)
    rwa [mul_one] at hs
  have hc' (l : Grid 4) : Continuous (fun u => ∫ w in (0:ℝ)..1, F l u w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=F l) (hc l) _ _
  have hd' : Continuous (fun u => ∫ w in (0:ℝ)..1, H u w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=H) hd _ _
  have hs := Approx.integral (f:=fun l u => ∫ w in (0:ℝ)..1, F l u w)
    (g:=fun u => ∫ w in (0:ℝ)..1, H u w) zero_le_one hc' hd'.continuousOn r.ordinary.summable hi hh
  simpa only [H,F,entryRaw,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,mul_one,heatLeg,gauss,cutoff,mul_assoc] using hs

end BoxSum
end Critical.TwoLoop.Quadrature

