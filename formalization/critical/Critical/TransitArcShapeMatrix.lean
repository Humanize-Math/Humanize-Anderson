import Critical.TransitArcShapeHessian

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

namespace Shape
variable {s t x q h v m u r A B D E : ℝ}
local notation "F" => correctionSymbol

open TwoLoop.Return.Difference TwoLoop.Return.Difference.GreenJet Modes
variable {Q G : KineticMatrix}
local notation "I" => Grid 4

theorem line_changes (h : GreenJet.Line x A B m D E r) (ht : 0 < t) :
    let f := fun z => poly m D E z * Shape.first t (poly x A B z)
    |f 1 - f 0| ≤ 100000*r/Real.sqrt t ∧
    |f 1-2*f 0+f (-1)| ≤ 14000000*r := by
  intro f
  let g := fun z => one t (poly x A B z) (slope A B z) (poly m D E z) (slope D E z)
  let q := fun z => two t (poly x A B z) (slope A B z) (2*B)
    (poly m D E z) (slope D E z) (2*E)
  have hf (z) : HasDerivAt f (g z) z :=
    one_deriv ht (poly_deriv x A B z) (poly_deriv m D E z) (h.positive z)
  have hg (z) : HasDerivAt g (q z) z :=
    two_deriv ht (poly_deriv x A B z) (poly_deriv m D E z)
      (slope_deriv A B z) (slope_deriv D E z) (h.positive z)
  constructor
  · have hh : ‖f 1-f 0‖ ≤ 100000*r/Real.sqrt t*‖(1:ℝ)-0‖ :=
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (hf z).differentiableAt)
        (fun z _ => by
          rw [(hf z).deriv,Real.norm_eq_abs]
          exact one_bound ht (h.positive z) h.nn (h.principal z)
            (h.dominates z) (h.tangent z)) trivial trivial
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hh
  · obtain ⟨z,_,he⟩ := middle hf hg
    rw [he]
    exact two_bound ht (h.positive z) h.nn (h.principal z)
      (by rw [abs_le];constructor <;> linarith only [h.speed])
      (h.dominates z) (h.tangent z) (by rw [abs_le];constructor <;> linarith only [abs_le.mp h.side])

def value (G Q : KineticMatrix) (t : ℝ) (j : I) :=
  (matrixSymbol G j - matrixSymbol 1 j) * Shape.first t (matrixSymbol Q j)

theorem changes (hr : 0 ≤ r) (hg : matrixCube G r) (hq : matrixCube Q (1/8))
    (ht : 0 < t) (j k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    |value G Q t (k+j)-value G Q t j| ≤ 100000*r/Real.sqrt t ∧
    |value G Q t (k+j)-2*value G Q t j+value G Q t (j-k)| ≤ 14000000*r := by
  let v := periodicFrequency 1 j
  let w := periodicFrequency 1 k
  change squareSum w ≤ 128 at hk
  have hl : GreenJet.Line (1+matrixForm Q v) (linear Q v w) (matrixForm Q w)
      (matrixForm G v-matrixForm 1 v) (linear G v w-linear 1 v w)
      (matrixForm G w-matrixForm 1 w) r := by
    refine ⟨hr,?_,?_,?_,?_⟩
    · constructor <;> linarith only [hq.elliptic w,squareSum_nonneg w,hk]
    · refine (matrixForm_change hr hg _).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hk hr]
    · intro z
      rw [form_line]
      linarith only [(hq.elliptic (v+z • w)).1, squareSum_nonneg (v+z • w)]
    · intro z
      rw [form_line,form_diff]
      exact relative hr hg hq _
  have h₁ : v+(1:ℝ) • w = periodicFrequency 1 (k+j) := by
    ext a
    simp [v,w,periodicFrequency,gridPoint,mul_add,add_comm]
  have h₂ : v+(-1:ℝ) • w = periodicFrequency 1 (j-k) := by
    ext a
    simp [v,w,periodicFrequency,gridPoint,mul_add,mul_sub,sub_eq_add_neg]
  have hh := line_changes hl ht
  simp only [form_diff,form_line,h₁,h₂,zero_smul,add_zero] at hh
  simpa only [value,matrixSymbol,add_sub_add_left_eq_sub] using hh


end Shape
end Critical.LinearFlow.Meter
