import Critical.PoissonCayley

/-! A Poisson inequality at i. We take limits only on the arc
corresponding to a fixed finite interval. Positivity on the rest of the
circle removes any condition at infinity. -/
noncomputable section
namespace Critical.Poisson
open Complex MeasureTheory Set Filter
open scoped Real Topology
set_option maxHeartbeats 420000

variable {F : ℂ → ℂ}

private theorem radial (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).re)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∫ x in (-1)..1, (F (cayley (circleMap 0 r (angle x)))).re) ≤ 2*π*(F I).re := by
  have hh : DifferentiableOn ℂ (F ∘ cayley) (Metric.closedBall 0 r) := by
    intro z hz
    have hu : ‖z‖ < 1 := (show ‖z‖ ≤ r by simpa using hz).trans_lt hr'
    exact ((hd _ (cayley_pos hu)).comp z (cayley_diff hu)).differentiableWithinAt
  have hc : Continuous (fun θ => (F (cayley (circleMap 0 r θ))).re) :=
    Complex.continuous_re.comp (hh.continuousOn.comp_continuous (continuous_circleMap _ _)
      (fun θ => circleMap_mem_closedBall _ hr.le θ))
  have hg (θ : ℝ) : 0 ≤ (F (cayley (circleMap 0 r θ))).re :=
    hp _ (cayley_pos (by rw [norm_circleMap_zero,abs_of_pos hr]; exact hr'))
  refine (arc_bound _ hc hg).trans_eq ?_
  simpa only [Function.comp_apply,cayley_zero] using circle_mean hr hh

private theorem pass_limit (G : ℝ → ℝ → ℝ) (hh : Continuous (Function.uncurry G))
    (B : ℝ) (hb : ∀ s : ℝ, 0 < s → (∫ x in (-1)..1, G s x) ≤ B) :
    (∫ x in (-1)..1, G 0 x) ≤ B := by
  have he : Continuous (fun s => ∫ x in (-1)..1, G s x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh _ _
  have hlim : Tendsto (fun s => ∫ x in (-1)..1, G s x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in (-1)..1, G 0 x)) := (he.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hb s hs

theorem mean (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hp : ∀ z : ℂ, 0 < z.im → 0 ≤ (F z).re) :
    (∫ x in (-1)..1, (F (x:ℂ)).re) ≤ 2*π*(F I).re := by
  let G (s x : ℝ) := (F (cayley (image (s,x)))).re
  have hh : Continuous (Function.uncurry G) :=
    Complex.continuous_re.comp (hc.comp_continuous image_continuous image_nonneg)
  have hb : (∫ x in (-1)..1, G 0 x) ≤ 2*π*(F I).re := by
    refine pass_limit G hh _ ?_
    intro s hs
    dsimp only [G,image]
    exact radial hd hp (radius_pos s) (radius_lt hs.ne')
  simpa only [G,image,radius_zero,cayley_angle] using hb

end Critical.Poisson

