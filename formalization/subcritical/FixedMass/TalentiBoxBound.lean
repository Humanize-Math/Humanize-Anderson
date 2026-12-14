import FixedMass.TalentiMarginal
import FixedMass.TalentiFlux
import FixedMass.TalentiPointwise

/-! Integrating the transport inequality and the four face contributions
on the source cube gives the finite-box Sobolev estimate. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators

noncomputable section
namespace FixedMass

private theorem talenti_box_weight_pos (x : Coordinates 4) : 0 < talentiWeight x :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem talenti_box_weight_cont : Continuous talentiWeight := by
  unfold talentiWeight
  fun_prop

private theorem talenti_box_density_cont (n : ℕ) :
    Continuous (fun x ↦ (talentiWeight x ^ n)⁻¹) :=
  (talenti_box_weight_cont.pow n).inv₀ (fun x ↦ pow_ne_zero _ (talenti_box_weight_pos x).ne')

private theorem talenti_box_weighted_integral {R S : ℝ} {f : Coordinates 4 → ℝ}
    (t : TalentiTransport R S f (fun y ↦ (talentiWeight y ^ 4)⁻¹)) :
    (∫ x, (talentiWeight (t.T x) + 3) * f x ∂talentiCube 4 R) =
      ((∫ x, f x ∂talentiCube 4 R) / (∫ y, (talentiWeight y ^ 4)⁻¹ ∂talentiCube 4 S)) *
        ((∫ y, (talentiWeight y ^ 3)⁻¹ ∂talentiCube 4 S) +
          3 * ∫ y, (talentiWeight y ^ 4)⁻¹ ∂talentiCube 4 S) := by
  have he (y : Coordinates 4) : (talentiWeight y + 3) * (talentiWeight y ^ 4)⁻¹ =
      (talentiWeight y ^ 3)⁻¹ + 3 * (talentiWeight y ^ 4)⁻¹ := by
    have h := talenti_box_weight_pos y
    field_simp
    ring
  rw [t.transport (fun y ↦ talentiWeight y + 3) (talenti_box_weight_cont.add continuous_const)]
  simp_rw [he]
  rw [integral_add (talentiCube_integrable S (talenti_box_density_cont 3))
    ((talentiCube_integrable S (talenti_box_density_cont 4)).const_mul 3), integral_const_mul]

private theorem talenti_box_partial_integrable {R : ℝ} {u : Coordinates 4 → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hs : ∀ x, R ≤ ‖x‖ → u x = 0) (i : Fin 4) :
    Integrable (fun x ↦ (talentiPartial u i x)^2) := by
  have hc : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Coordinates 4) R)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun h ↦ hx (hs x h.le))
  have hp : Continuous (talentiPartial u i) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpc : HasCompactSupport (talentiPartial u i) :=
    hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
  exact (hp.pow 2).integrable_of_hasCompactSupport
    (hpc.comp_left (g := fun a : ℝ ↦ a^2) (by norm_num))

set_option maxHeartbeats 1400000 in
theorem talentiBoxBound_of_transport
    (h : ∀ {R S : ℝ}, 0 < R → 0 < S → ∀ (f g : Coordinates 4 → ℝ),
      Continuous f → Continuous g → (∀ x, 0 < f x) → (∀ x, 0 < g x) →
        Nonempty (TalentiTransport R S f g)) : TalentiBoxBound := by
  intro R S a hR hS ha u hu hs
  let v := talentiV u a
  let f (x : Coordinates 4) := v x ^ 4
  let g (y : Coordinates 4) := (talentiWeight y ^ 4)⁻¹
  let A := ∫ x, f x ∂talentiCube 4 R
  let B := ∫ y, g y ∂talentiCube 4 S
  let J := ∫ y, (talentiWeight y ^ 3)⁻¹ ∂talentiCube 4 S
  let r := Real.sqrt (Real.sqrt (B / A))
  let M := ∫ _ : Coordinates 3, (1:ℝ) ∂talentiCube 3 R
  have hv : Continuous v :=
    Real.continuous_sqrt.comp ((hu.continuous.pow 2).add continuous_const)
  have hvp (x : Coordinates 4) : 0 < v x := Real.sqrt_pos.mpr (by positivity)
  have hf : Continuous f := hv.pow 4
  have hg : Continuous g := talenti_box_density_cont 4
  have hfp (x : Coordinates 4) : 0 < f x := pow_pos (hvp x) _
  have hgp (y : Coordinates 4) : 0 < g y := inv_pos.mpr (pow_pos (talenti_box_weight_pos y) _)
  have hA : 0 < A := talentiCube_integral_pos hR hf hfp
  have hB : 0 < B := talentiCube_integral_pos hS hg hgp
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hB hA))
  have hr4 : r^4 = B / A := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, show r^2 = Real.sqrt (B/A) from
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (div_pos hB hA).le]
  obtain ⟨t⟩ := h hR hS f g hf hg hfp hgp
  have hjac (x : Coordinates 4) :
      (∏ i, t.D i x) = (r * v x * talentiWeight (t.T x))^4 := by
    rw [t.jac, mul_pow, mul_pow, hr4]
    change (B/A) * (v x)^4 / (talentiWeight (t.T x)^4)⁻¹ = _
    rw [div_inv_eq_mul]
  let F (i : Fin 4) (x : Coordinates 4) :=
    3*v x*u x*talentiPartial u i x*t.T x i + v x^3*t.D i x
  let G (i : Fin 4) (x : Coordinates 4) := (talentiPartial u i x)^2
  let H (x : Coordinates 4) := (talentiWeight (t.T x) + 3) * f x
  have hF (i : Fin 4) : Integrable (F i) (talentiCube 4 R) := by
    have hp : Continuous (talentiPartial u i) :=
      (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    exact talentiCube_integrable R
      (((((continuous_const.mul hv).mul hu.continuous).mul hp).mul (t.diag i).cont).add
        ((hv.pow 3).mul (t.diag i).contD))
  have hG (i : Fin 4) : Integrable (G i) := talenti_box_partial_integrable hu hs i
  have hG' (i : Fin 4) : Integrable (G i) (talentiCube 4 R) := (hG i).restrict
  have hH : Integrable H (talentiCube 4 R) :=
    talentiCube_integrable R (((talenti_box_weight_cont.comp t.cont).add continuous_const).mul hf)
  have hpoint (x : Coordinates 4) :
      4*r^2*H x ≤ 4*r*(∑ i, F i x) + 3*(∑ i, G i x) := by
    have hux : (u x)^2 ≤ (v x)^2 := by
      rw [show (v x)^2 = (u x)^2 + a^2 from Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact talentiPointwise (hvp x) hr hux (t.T x) (fun i ↦ t.D i x)
      (fun i ↦ talentiPartial u i x) (fun i ↦ (t.diag i).pos x) (hjac x)
  have hInt : (∫ x, 4*r^2*H x ∂talentiCube 4 R) ≤
      ∫ x, (4*r*(∑ i, F i x) + 3*(∑ i, G i x)) ∂talentiCube 4 R :=
    integral_mono (hH.const_mul _) (((integrable_finset_sum _ (fun i _ ↦ hF i)).const_mul _).add
      ((integrable_finset_sum _ (fun i _ ↦ hG' i)).const_mul _)) hpoint
  have hTI : (∫ x, H x ∂talentiCube 4 R) = A/B * (J + 3*B) :=
    talenti_box_weighted_integral t
  have hFlux (i : Fin 4) : (∫ x, F i x ∂talentiCube 4 R) = 2*S*a^3*M :=
    talentiFlux hR ha hu hs (t.diag i)
  have hGrad : (∑ i, ∫ x, G i x ∂talentiCube 4 R) ≤ gradientEnergy4 (talentiPartial u) :=
    Finset.sum_le_sum fun i _ ↦ integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun x ↦ sq_nonneg _) (hG i)
  rw [integral_const_mul, hTI,
    integral_add ((integrable_finset_sum _ (fun i _ ↦ hF i)).const_mul _)
      ((integrable_finset_sum _ (fun i _ ↦ hG' i)).const_mul _),
    integral_const_mul, integral_const_mul, integral_finset_sum _ (fun i _ ↦ hF i),
    integral_finset_sum _ (fun i _ ↦ hG' i)] at hInt
  simp only [hFlux, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hInt
  refine hInt.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hGrad (by norm_num : (0:ℝ) ≤ 3)))
  change 4*r*((↑(4:ℕ):ℝ)*(2*S*a^3*M)) ≤ 32*r*S*a^3*M
  norm_num
  exact le_of_eq (by ring)

end FixedMass
