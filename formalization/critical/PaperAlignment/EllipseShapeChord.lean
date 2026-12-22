import PaperAlignment.ShapeTrace

/-! The derivative of the autocorrelation is affine on the interpolation.
Its integrated moment is the difference of the endpoint moments. -/

noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Set TwoLoop.Return
open scoped Matrix
local notation "X" => Coordinates 4
set_option maxHeartbeats 650000
open TwoLoop.Return.FinitePart Modes
variable (m n : UnitTorusMollifier) {t : ℝ} (i j : Fin 4)

def mixed (m n : UnitTorusMollifier) :=
  convolution m.φ n.φ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem mixed_int : Integrable (mixed m n) :=
  (density_int m).integrable_convolution _ (density_int n)

theorem mixed_symm (x : X) : mixed m n x = mixed n m x := by
  unfold mixed
  rw [convolution_mul,convolution_mul_swap]
  exact integral_congr_ae (.of_forall fun y => mul_comm _ _)

theorem mixed_point_int (x : X) : Integrable (fun y => m.φ y * n.φ (x-y)) :=
  (density_support n).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    (density_int m).locallyIntegrable n.smooth.continuous x

theorem direction_chord (ht : t ∈ Icc (0:ℝ) 1) (x : X) :
    direction m n t ht x =
    2*((1-t)*(mixed m n x - (pair m).φ x) + t*((pair n).φ x - mixed m n x)) := by
  have he (y : X) :
      (segment m n t ht).φ y * drift m n (x-y) =
        (1-t)*(m.φ y * n.φ (x-y) - m.φ y * m.φ (x-y)) +
          t*(n.φ y * n.φ (x-y) - n.φ y * m.φ (x-y)) := by
    simp only [FinitePart.segment,drift]
    ring
  have hm := (mixed_point_int m n x).sub' (mixed_point_int m m x)
  have hn := (mixed_point_int n n x).sub' (mixed_point_int n m x)
  rw [direction,convolution_mul]
  simp_rw [he]
  rw [integral_add (hm.const_mul (1-t)) (hn.const_mul t),
    integral_const_mul,integral_const_mul,integral_sub (mixed_point_int m n x) (mixed_point_int m m x),
    integral_sub (mixed_point_int n n x) (mixed_point_int n m x)]
  change 2*((1-t)*(mixed m n x - (pair m).φ x) + t*((pair n).φ x - mixed n m x)) = _
  rw [mixed_symm n m]

theorem angle_moment_chord (ht : t ∈ Icc (0:ℝ) 1) :
    moment origin (direction m n t ht) i j =
      2*((1-t)*(moment origin (mixed m n) i j - moment origin (pair m).φ i j) +
              t*(moment origin (pair n).φ i j - moment origin (mixed m n) i j)) := by
  let R := ratioEntry origin i j
  have hm := ratio_int (density_int (pair m)) origin_mem i j
  have hn := ratio_int (density_int (pair n)) origin_mem i j
  have hx := ratio_int (mixed_int m n) origin_mem i j
  have he (x : X) : R x * direction m n t ht x =
      2*((1-t)*(R x * mixed m n x - R x * (pair m).φ x) +
              t*(R x * (pair n).φ x - R x * mixed m n x)) := by
    rw [direction_chord]
    ring
  change (∫ x, R x * direction m n t ht x) = _
  simp_rw [he]
  unfold R
  rw [integral_const_mul,integral_add ((hx.sub' hm).const_mul (1-t)) ((hn.sub' hx).const_mul t),
    integral_const_mul,integral_const_mul,integral_sub hx hm,integral_sub hn hx]
  rfl

end Critical.Shape.Ellipse
end
