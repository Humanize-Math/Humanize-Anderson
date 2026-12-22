import Critical.OriginMatrixHessian

/-! Quadratic interpolation along a short lattice direction. The test
form may have either sign and need not be elliptic. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference.GreenJet
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 320000
variable {x v m u t r A B D E : ℝ} {Q G : KineticMatrix}
local notation "I" => Grid 4
local notation "K" => cutoffGreenSymbol
local notation "H" => freeHeatSymbol

structure Line (x A B m D E r : ℝ) : Prop where
  nn : 0 ≤ r
  speed : 0 ≤ B ∧ B ≤ 256
  side : |E| ≤ 512*r
  positive : ∀ z, 0 < poly x A B z
  dominates : ∀ z, |poly m D E z| ≤ 8*r*poly x A B z

variable (h : Line x A B m D E r)
include h

theorem Line.principal (z : ℝ) :
    |slope A B z| ≤ 32*Real.sqrt (poly x A B z) := by
  have hh : slope A B z ^ 2 ≤ 4*B*poly x A B z := by
    apply discriminant
    intro w
    convert (h.positive (z+w)).le using 1
    unfold poly slope
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (h.positive _).le]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.speed.2]) (h.positive z).le)

theorem Line.tangent (z : ℝ) :
    |slope D E z| ≤ 1024*r*Real.sqrt (poly x A B z) := by
  let w := Real.sqrt (poly x A B z)
  have hw : 0 < w := Real.sqrt_pos.mpr (h.positive z)
  have hw' : w^2 = poly x A B z := Real.sq_sqrt (h.positive z).le
  have hr := h.nn
  have hf := (abs_sub _ _).trans (add_le_add (h.dominates (z+w/16)) (h.dominates (z-w/16)))
  rw [show poly m D E (z+w/16)-poly m D E (z-w/16) = slope D E z * (w/8)
    by unfold poly slope; ring,abs_mul,abs_of_pos (by positivity : 0 < w/8)] at hf
  apply le_of_mul_le_mul_right _ (by positivity : 0 < w/8)
  refine hf.trans ?_
  change _ ≤ 1024*r*w*(w/8)
  have hp := mul_le_mul_of_nonneg_left h.speed.2 (mul_nonneg hr (sq_nonneg w))
  unfold poly at hw' ⊢
  linarith only [hp,congrArg (fun b => r*b) hw', mul_nonneg hr (sq_nonneg w)]

theorem Line.differences (ht : 0 < t) :
    let f := fun z => poly m D E z * K t (poly x A B z)
    |f 1 - f 0| ≤ 1280*r*Real.sqrt t ∧
    |f 1-2*f 0+f (-1)| ≤ 100000*r*t := by
  intro f
  let g := fun z => first t (poly x A B z) (slope A B z) (poly m D E z) (slope D E z)
  let q := fun z => second t (poly x A B z) (slope A B z) (2*B)
    (poly m D E z) (slope D E z) (2*E)
  have hf (z) : HasDerivAt f (g z) z :=
    first_jet (poly_deriv x A B z) (poly_deriv m D E z) (h.positive z)
  have hg (z) : HasDerivAt g (q z) z :=
    second_jet (poly_deriv x A B z) (poly_deriv m D E z)
      (slope_deriv A B z) (slope_deriv D E z) (h.positive z)
  constructor
  · have hh : ‖f 1-f 0‖ ≤ 1280*r*Real.sqrt t*‖(1:ℝ)-0‖ :=
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (hf z).differentiableAt)
        (fun z _ => by
          rw [(hf z).deriv,Real.norm_eq_abs]
          exact first_bound ht (h.positive z) h.nn (h.principal z)
            (h.dominates z) (h.tangent z)) trivial trivial
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hh
  · obtain ⟨z,_,he⟩ := middle hf hg
    rw [he]
    exact second_bound ht (h.positive z) h.nn (h.principal z)
      (by rw [abs_le];constructor <;> linarith only [h.speed])
      (h.dominates z) (h.tangent z) (by rw [abs_le];constructor <;> linarith only [abs_le.mp h.side])

end Critical.TwoLoop.Return.Difference.GreenJet
