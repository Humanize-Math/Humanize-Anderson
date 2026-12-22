import PaperAlignment.EllipseShapeMap
import PaperAlignment.EllipsePolarBasic

/-! Reflection across the bisecting hyperplane. This argument uses the
Euclidean square explicitly, since Coordinates carries the product norm. -/

noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Set TwoLoop.Return
open scoped Matrix
local notation "X" => Coordinates 4
set_option maxHeartbeats 650000

def radial (m : UnitTorusMollifier) := Radial m.φ

theorem square_dot (x : X) : square x = x ⬝ᵥ x := by simp only [square,dotProduct,sq]

theorem square_pos_of_ne {x : X} (hx : x ≠ 0) : 0 < square x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

private def flipAcross (v : X) : X →ₗ[ℝ] X where
  toFun x := x - ((2*(x ⬝ᵥ v))/(v ⬝ᵥ v)) • v
  map_add' x y := by
    simp only [add_dotProduct,mul_add,add_div,add_smul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply,smul_dotProduct,smul_eq_mul,smul_sub,smul_smul]
    rw [show 2*(c*(x ⬝ᵥ v))/(v ⬝ᵥ v) = c*(2*(x ⬝ᵥ v)/(v ⬝ᵥ v)) by ring]

private theorem flip_inv {v : X} (hv : v ≠ 0) (x : X) :
    flipAcross v (flipAcross v x) = x := by
  have hn := (square_dot v ▸ square_pos_of_ne hv : 0 < v ⬝ᵥ v)
  change x - ((2*(x ⬝ᵥ v))/(v ⬝ᵥ v)) • v -
    (2*((x - ((2*(x ⬝ᵥ v))/(v ⬝ᵥ v)) • v) ⬝ᵥ v)/(v ⬝ᵥ v)) • v = x
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hn.ne',
    show x ⬝ᵥ v - 2*(x ⬝ᵥ v) = -(x ⬝ᵥ v) by ring,mul_neg,neg_div,neg_smul]
  abel

private theorem flip_preserve {v : X} (hv : v ≠ 0) (x : X) :
    square (flipAcross v x) = square x := by
  have hn : v ⬝ᵥ v ≠ 0 := (square_dot v ▸ square_pos_of_ne hv : 0 < v ⬝ᵥ v).ne'
  let r := 2*(x ⬝ᵥ v)/(v ⬝ᵥ v)
  rw [square_dot,square_dot]
  change (x-r • v) ⬝ᵥ (x-r • v) = _
  rw [sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,dotProduct_comm v x]
  simp only [smul_eq_mul,r,div_mul_cancel₀ _ hn]
  ring

private theorem flip_volume {v : X} (hv : v ≠ 0) :
    MeasurePreserving (flipAcross v) volume volume := by
  apply volume_preserving
  have he : (flipAcross v).comp (flipAcross v) = LinearMap.id := LinearMap.ext (flip_inv hv)
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  rw [← Real.sqrt_sq_eq_abs,sq,hd,Real.sqrt_one]

theorem pair_radial (m : UnitTorusMollifier) (hm : radial m) : radial (pair m) := by
  intro x y he
  by_cases h : x = y
  · rw [h]
  let v := x-y
  have hv : v ≠ 0 := sub_ne_zero.mpr h
  have hd : 2*(x ⬝ᵥ v) = v ⬝ᵥ v := by
    rw [square_dot,square_dot] at he
    unfold v
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x]
    linarith only [he]
  have hx : flipAcross v x = y := by
    change x - ((2*(x ⬝ᵥ v))/(v ⬝ᵥ v)) • v = y
    rw [hd,div_self (square_dot v ▸ (square_pos_of_ne hv).ne'),one_smul]
    exact sub_sub_cancel x y
  rw [← hx]
  exact (pair_transport m m _ (flip_volume hv) (fun z => hm _ _ (flip_preserve hv z)) x).symm

end Critical.Shape.Ellipse
end
