import PaperAlignment.FormPaperTest
import PaperAlignment.FormDomain

/-! Change observation units in dimension four. The power two on
each function is fixed by the Jacobian of Lebesgue measure. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000

variable {a b t : ℝ} (ha : 0 < a)
local notation "μ" => (volume : Measure (Coordinates 4))

def scaled (a : ℝ) (f : X → ℝ) (x : X) := a^2*f (a • x)

theorem mem (ha : 0 < a) {f : X → ℝ} (hf : MemLp f 2 μ) :
    MemLp (scaled a f) 2 μ := by
  have hh : MemLp f 2 ((μ).map (fun x : X => a • x)) := by
    rw [Measure.map_addHaar_smul volume ha.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (hh.comp_of_map (measurable_const_smul a).aemeasurable).const_mul _

def apply (f : H) := (mem ha (Lp.memLp f)).toLp (scaled a f)

theorem act (f : H) : ⇑(apply ha f) =ᵐ[μ] scaled a f :=
  (mem ha (Lp.memLp f)).coeFn_toLp

theorem integrate (ha : 0 < a) (f : X → ℝ) :
    (∫ x, f (a • x)) = (a^4)⁻¹ * (∫ x, f x) := by
  have h := Measure.integral_comp_smul_of_nonneg μ f a (hR := ha.le)
  have he : Module.finrank ℝ X = 4 := by
    change Module.finrank ℝ (Fin 4 → ℝ) = 4
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [he,smul_eq_mul] at h
  exact h

theorem norm_apply (f : H) : ‖apply ha f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← square,← square]
  have h : (∫ x, (apply ha f x)^2) = ∫ x, a^4*(f (a • x))^2 := by
    apply integral_congr_ae
    filter_upwards [act ha f] with x hx
    rw [hx,scaled]
    ring
  rw [h,integral_const_mul,integrate ha (fun y => (f y)^2),← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

def dilate : H →ₗᵢ[ℝ] H where
  toFun := apply ha
  map_add' f g := by
    apply Lp.ext
    have hg := (Measure.quasiMeasurePreserving_smul μ ha.ne').ae (Lp.coeFn_add f g)
    filter_upwards [act ha (f+g),act ha f,act ha g,Lp.coeFn_add (apply ha f) (apply ha g),hg]
      with x h₁ h₂ h₃ h₄ h₅
    change (f+g : H) (a • x) = f (a • x) + g (a • x) at h₅
    simp only [h₁,h₄,Pi.add_apply,h₂,h₃,scaled,h₅,mul_add]
  map_smul' c f := by
    apply Lp.ext
    have hf := (Measure.quasiMeasurePreserving_smul μ ha.ne').ae (Lp.coeFn_smul c f)
    filter_upwards [act ha (c • f),act ha f,Lp.coeFn_smul c (apply ha f),hf]
      with x h₁ h₂ h₃ h₄
    change (c • f : H) (a • x) = c * f (a • x) at h₄
    change apply ha (c • f) x = (c • apply ha f : H) x
    simp only [h₁,h₃,Pi.smul_apply,h₂,scaled,h₄,smul_eq_mul]
    ring
  norm_map' := norm_apply ha

theorem dilate_coe {f : H} {g : X → ℝ} (h : ⇑f =ᵐ[μ] g) :
    ⇑(dilate ha f) =ᵐ[μ] scaled a g := by
  refine (act ha f).trans ?_
  filter_upwards [(Measure.quasiMeasurePreserving_smul μ ha.ne').ae h] with x hx
  exact congrArg (a^2 * ·) hx

theorem dilate_inv (f : H) : dilate ha (dilate (inv_pos.mpr ha) f) = f := by
  apply Lp.ext
  refine (dilate_coe ha (act (inv_pos.mpr ha) f)).trans (.of_forall fun x => ?_)
  rw [scaled,scaled,inv_smul_smul₀ ha.ne',inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

end Critical.Form.Units
