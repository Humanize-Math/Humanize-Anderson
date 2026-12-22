import Critical.MaskResponseExtend
import Critical.MaskResponseDerivative
import Mathlib.Analysis.BoundedVariation

/-! The extended reading has the same Fréchet differential on gapped
histories. Along arbitrary Lipschitz histories the scalar weak derivative
is controlled even outside the gapped region. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout
open scoped FixedMass InnerProductSpace Topology NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {a : RealAxis.HeatSymbol} {A : Hamiltonian}
  (S : Set UnitTorus) (p : UnitTorusL2) {t δ : ℝ}

theorem extended_derivative (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t δ) :
    HasFDerivAt (fun V => extended a (shift A V) t δ S p)
      (variationForm t (dirichlet S ht hd hg p)) 0 := by
  apply (reading_derivative S p ht hd hg).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0:UnitTorusOperator) (show 0 < δ/(2*t) by positivity)]
    with V hV
  rw [Metric.mem_ball,dist_zero_right] at hV
  exact extended_eq S p ht hd (shift_lower ht hg hV.le)

theorem extended_diff (a : RealAxis.HeatSymbol) (A : Hamiltonian)
    (ht : 0 < t) (hd : 0 < δ) (U V : UnitTorusOperator) :
    |extended a (shift A U) t δ S p - extended a (shift A V) t δ S p| ≤
      (16*t*‖p‖^2/δ^2)*‖U-V‖ := by
  have hh := extended_lipschitz (a := a) (A := shift A V) S p ht hd (U-V)
  rwa [← shift_add,add_sub_cancel] at hh

theorem extended_path (a : RealAxis.HeatSymbol) (A : Hamiltonian)
    (ht : 0 < t) (hd : 0 < δ) {V : ℝ → UnitTorusOperator} {K : ℝ}
    (hk : 0 ≤ K) (hV : ∀ x y, ‖V x - V y‖ ≤ K * |x-y|) :
    LipschitzWith ⟨16*t*‖p‖^2/δ^2*K,by positivity⟩
      (fun x => extended a (shift A (V x)) t δ S p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact (extended_diff S p a A ht hd _ _).trans ((mul_le_mul_of_nonneg_left (hV x y)
    (show 0 ≤ 16*t*‖p‖^2/δ^2 by positivity)).trans_eq (mul_assoc _ _ _).symm)

theorem extended_path_deriv (a : RealAxis.HeatSymbol) (A : Hamiltonian)
    (ht : 0 < t) (hd : 0 < δ) {V : ℝ → UnitTorusOperator} {K : ℝ}
    (hk : 0 ≤ K) (hV : ∀ x y, ‖V x - V y‖ ≤ K * |x-y|) :
    let f := fun x => extended a (shift A (V x)) t δ S p
    ∀ᵐ x : ℝ, HasDerivAt f (deriv f x) x ∧ |deriv f x| ≤ 16*t*‖p‖^2/δ^2*K := by
  have h := extended_path S p a A ht hd hk hV
  filter_upwards [h.ae_differentiableAt_real] with x hx
  refine ⟨hx.hasDerivAt,?_⟩
  rw [← Real.norm_eq_abs]
  exact hx.hasDerivAt.le_of_lipschitz h

end Critical.Shield.Local

