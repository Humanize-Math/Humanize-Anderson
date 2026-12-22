import Critical.LoopBlend

/-! The volume-preserving two-plane dilation and transport of convolution. -/

noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Set TwoLoop.Return
open scoped Matrix
local notation "X" => Coordinates 4
set_option maxHeartbeats 650000

variable {a : ℝ}

def weights (a : ℝ) (i : Fin 4) := if i.val < 2 then a else a⁻¹
def S (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (weights a)
def stretch (a : ℝ) : X →ₗ[ℝ] X := Matrix.toLin' (S a)

theorem stretch_apply (a : ℝ) (x : X) (i : Fin 4) :
    stretch a x i = weights a i * x i := by
  rw [stretch,Matrix.toLin'_apply,S,Matrix.mulVec_diagonal]

theorem det_S (ha : 0 < a) : (S a).det = 1 := by
  rw [S,Matrix.det_diagonal]
  simp [weights,Fin.prod_univ_succ]
  field_simp

theorem stretch_cancel (ha : 0 < a) (x : X) :
    stretch a⁻¹ (stretch a x) = x := by
  funext i
  rw [stretch_apply,stretch_apply,weights,weights]
  split <;> field_simp

theorem stretch_cancel' (ha : 0 < a) (x : X) :
    stretch a (stretch a⁻¹ x) = x := by
  simpa only [inv_inv] using stretch_cancel (inv_pos.mpr ha) x

theorem volume_preserving (T : X →ₗ[ℝ] X) (hd : |LinearMap.det T| = 1) :
    MeasurePreserving T volume volume := by
  have hn : LinearMap.det T ≠ 0 := by intro h; simp [h] at hd
  refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hn,abs_inv,hd]
  simp

theorem stretch_volume (ha : 0 < a) : MeasurePreserving (stretch a) volume volume := by
  apply volume_preserving
  rw [stretch,LinearMap.det_toLin',det_S ha,abs_one]

theorem transport (T : X →ₗ[ℝ] X) (hT : MeasurePreserving T volume volume)
    (f : X → ℝ) (hf : Measurable f) :
    (∫ x, f (T x)) = ∫ x, f x := by
  have h := integral_map (μ:=volume) hT.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hT.map_eq] at h
  exact h.symm

theorem pair_transport (m n : UnitTorusMollifier) (T : X →ₗ[ℝ] X)
    (hT : MeasurePreserving T volume volume) (h : ∀ x, n.φ (T x) = m.φ x) (x : X) :
    (pair n).φ (T x) = (pair m).φ x := by
  change convolution n.φ n.φ _ volume _ = convolution m.φ m.φ _ volume _
  rw [convolution_mul,convolution_mul]
  have hm : Measurable (fun y => n.φ y * n.φ (T x-y)) :=
    (n.smooth.continuous.mul (n.smooth.continuous.comp (continuous_const.sub continuous_id))).measurable
  rw [← transport T hT _ hm]
  simp only [← map_sub,h]

def deform (m : UnitTorusMollifier) (ha : 0 < a) : UnitTorusMollifier where
  φ x := m.φ (stretch a⁻¹ x)
  radius := ‖(stretch a).toContinuousLinearMap‖*m.radius
  bound := m.bound
  radius_nonneg := mul_nonneg (norm_nonneg _) m.radius_nonneg
  support x hx := by
    apply m.support
    by_contra! h
    apply (not_le_of_gt hx)
    have h₀ := (stretch a).toContinuousLinearMap.le_opNorm (stretch a⁻¹ x)
    change ‖stretch a (stretch a⁻¹ x)‖ ≤ _ at h₀
    rw [stretch_cancel' ha] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  bounded x := m.bounded _
  smooth := m.smooth.comp (stretch a⁻¹).toContinuousLinearMap.contDiff
  even x := by rw [map_neg,m.even]
  nonneg x := m.nonneg _
  mass := (transport _ (stretch_volume (inv_pos.mpr ha)) m.φ m.smooth.continuous.measurable).trans m.mass

theorem deform_stretch (m : UnitTorusMollifier) (ha : 0 < a) (x : X) :
    (deform m ha).φ (stretch a x) = m.φ x := by
  simp only [deform,stretch_cancel ha]

theorem pair_stretch (m : UnitTorusMollifier) (ha : 0 < a) (x : X) :
    (pair (deform m ha)).φ (stretch a x) = (pair m).φ x :=
  pair_transport m (deform m ha) _ (stretch_volume ha) (deform_stretch m ha) x

theorem twice_stretch (m : UnitTorusMollifier) (ha : 0 < a) (x : X) :
    (pair (pair (deform m ha))).φ (stretch a x) = (pair (pair m)).φ x :=
  pair_transport (pair m) _ _ (stretch_volume ha) (pair_stretch m ha) x

end Critical.Shape.Ellipse
end
