import PaperAlignment.FormEquation

/-! No surviving activation implies equality with the unscreened inverse.
The uniqueness argument uses distributional equations, without requiring
a screened solution to solve the equation on all of H¹. -/
noncomputable section
namespace Critical.Form
open FixedMass PAM4D MeasureTheory
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2400

variable {s κ μ : ℝ} {hs : 0 < s} {h f u v : H} {B : X → ℝ} {R P : Op}

theorem difference (hu : hasWeakNegativeLaplacian4 u (rhs hs h f u))
    (hv : hasWeakNegativeLaplacian4 v (rhs hs h f v)) :
    hasWeakNegativeLaplacian4 (u-v : H)
      (fun x => -(rareEuclideanCorrection hs (u-v)) x + h x * (u-v : H) x) := by
  intro k
  have hi (z : H) : Integrable (fun x => z x*k.negativeLaplacian x) :=
    (Lp.memLp z).integrable_mul
      (k.continuous_negativeLaplacian.memLp_of_hasCompactSupport
        (p := 2) k.hasCompactSupport_negativeLaplacian)
  have he := congrArg₂ (· - ·) (hu k) (hv k)
  dsimp only at he
  rw [← integral_sub (hi u) (hi v),← integral_sub (test_integrable h f u k)
    (test_integrable h f v k)] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    simp only [hx,Pi.sub_apply,sub_mul]
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f (rareEuclideanCorrection hs u),
      Lp.coeFn_sub f (rareEuclideanCorrection hs v),
      Lp.coeFn_sub (rareEuclideanCorrection hs u) (rareEuclideanCorrection hs v),
      Lp.coeFn_sub u v] with x hx hy hz ht
    simp only [rhs,map_sub,hx,hy,hz,ht,Pi.sub_apply]
    ring

theorem unique (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    (hu4 : MemLp (⇑u) 4 volume) (hv4 : MemLp (⇑v) 4 volume)
    (hu : hasWeakNegativeLaplacian4 u (rhs hs h f u))
    (hv : hasWeakNegativeLaplacian4 v (rhs hs h f v)) : u = v := by
  have hp : 0 ≤ ∫ x, (rareEuclideanCorrection hs (u-v)) x * (u-v : H) x := by
    rw [← pairing,real_inner_comm]
    exact rareEuclideanCorrection_form_nonneg hs _
  have small : Real.sqrt (∫ x, h x ^ 2) ≤ (1-κ) * Real.sqrt sobolevSq := by
    rwa [square,Real.sqrt_sq (norm_nonneg _)]
  have hw : MemLp (⇑(u-v : H)) 4 volume :=
    (memLp_congr_ae (Lp.coeFn_sub u v)).mpr (hu4.sub hv4)
  exact sub_eq_zero.mp (rare_unscreened_homogeneous_weak_solution_eq_zero
    talenti_sharp_sobolev_four (u-v) hw (rareEuclideanCorrection hs) hp h
    (Lp.memLp _) hk hk' small (difference hu hv))

theorem inverse_four (hp : IsInverse hs h P) (f : H) : MemLp (⇑(P f)) 4 volume := by
  obtain ⟨U,_,rfl⟩ := hp
  exact four _

theorem inverse_unique (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    (hp : IsInverse hs h P) (hr : IsInverse hs h R) : P = R := by
  apply ContinuousLinearMap.ext
  intro f
  exact unique hk hk' hh (inverse_four hp f) (inverse_four hr f)
    (inverse_eqn hp f) (inverse_eqn hr f)

theorem no_screen (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    (hr : Screened hs h μ B R) (hp : IsInverse hs h P)
    (hz : ∀ᵐ x ∂(volume : Measure X), B x = 0) : R = P := by
  apply ContinuousLinearMap.ext
  intro f
  refine unique hk hk' hh (hr.four f) (inverse_four hp f) ?_ (inverse_eqn hp f)
  intro k
  rw [hr.equation f k]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  simp only [rhs,rareFormFirstSource,hx,mul_zero,zero_mul,sub_zero]

end Critical.Form