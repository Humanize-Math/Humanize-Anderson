import Critical.ClockTreeCollapse

/-! Completing both Gaussian gaps for a joined four-slot tree. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}


namespace BoxSum
open Twist
variable {a b c e u w : ℝ}

theorem split (hs : ∀ i j, G i j = G j i) (x y : Fin 4 → ℝ) (a b : ℝ) :
    matrixForm G (a • x+b • y) =
      a^2*matrixForm G x+b^2*matrixForm G y + 2*a*b*(x ⬝ᵥ (G *ᵥ y)) := by
  have he : matrixForm G (b • y) = b^2 * matrixForm G y := by
    simpa [matrixForm] using polar hs y 0 b
  rw [polar hs,he,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  ring

def drift (a b c e u w : ℝ) := (a*b*u+c*e*w)/pivot b e u w

theorem scalar (X Y Z : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    Y + u*(a^2*X+b^2*Y+2*a*b*Z) + w*(c^2*X+e^2*Y+2*c*e*Z) =
      (ratio a b c e u w-1)*X +
        pivot b e u w*((drift a b c e u w)^2*X+Y+2*drift a b c e u w*Z) := by
  have hp := zero_lt_one.trans_le (pivot_ge b e u w)
  rw [ratio,add_sub_cancel_left,drift]
  field_simp
  simp only [outer,pivot,max_eq_right hu,max_eq_right hw]
  ring

def Mix (k : Grid 4) (m : Grid 4 → Grid 4) (a b : ℝ) : Prop :=
  ∀ l, point (m l) = a • point k + b • point l

theorem complete {k : Grid 4} {f g : Grid 4 → Grid 4} (hf : Mix k f a b)
    (hg : Mix k g c e) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hs : ∀ i j, G i j = G j i) (t : ℝ) (l : Grid 4) :
    gauss G t 1 l * gauss G t u (f l) * gauss G t w (g l) =
      eRaw G k (ratio a b c e u w) t *
        shiftedHeat G t (pivot b e u w) (drift a b c e u w • point k) l := by
  have hr : eRaw G k (ratio a b c e u w) t = gauss G t (ratio a b c e u w-1) k := by
    unfold eRaw gauss; rw [neg_mul]
  rw [hr,gauss_eq,gauss_eq,gauss_eq,gauss_eq,shiftedHeat,hf,hg,split hs,split hs,
    add_comm (point l),polar hs,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  linear_combination -(4*Real.pi^2*t) *
    scalar (a:=a) (b:=b) (c:=c) (e:=e) (matrixForm G (point k)) (matrixForm G (point l))
      (point k ⬝ᵥ (G *ᵥ point l)) hu hw

end BoxSum
end Critical.TwoLoop.Quadrature

