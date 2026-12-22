import PaperAlignment.FormUnitDilation

/-! Exact heat and tested-product formulas after changing the observation radius. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000

variable {a b t : ℝ} (ha : 0 < a)
local notation "μ" => (volume : Measure (Coordinates 4))


local notation "heat" => rareEuclideanHeatAtTime

theorem heat_scaled (ha : 0 < a) (t : ℝ) (g : X → ℝ) :
    rareScaledHeatFn t (scaled a g) = scaled a (rareScaledHeatFn (a^2*t) g) := by
  funext x
  simp only [rareScaledHeatFn,scaled,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le,
    smul_sub,mul_smul]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem heat_dilate (t : ℝ) (f : H) :
    heat t (dilate ha f) = dilate ha (heat (a^2*t) f) := by
  apply Lp.ext
  have he : ⇑(heat (a^2*t) f) =ᵐ[μ] rareScaledHeatFn (a^2*t) f := by
    simpa only [Lp.toLp_coeFn] using
      rareEuclideanHeatAtTime_coe_of_toLp (a^2*t) f (Lp.memLp f)
  refine (rareEuclideanHeatAtTime_coe_of_toLp t _ (mem ha (Lp.memLp f))).trans ?_
  rw [heat_scaled ha]
  exact (dilate_coe ha he).symm

theorem product (h f g : H) :
    (∫ x, dilate ha h x * (dilate ha f x * dilate ha g x)) =
      a^2 * (∫ x, h x * (f x * g x)) := by
  let G (x : X) := h x * (f x * g x)
  have he : (∫ x, dilate ha h x * (dilate ha f x * dilate ha g x)) =
      ∫ x, a^6 * G (a • x) := by
    apply integral_congr_ae
    filter_upwards [act ha h,act ha f,act ha g] with x hh hf hg
    change apply ha h x * (apply ha f x * apply ha g x) = _
    rw [hh,hf,hg]
    unfold scaled G
    ring
  rw [he,integral_const_mul,integrate ha G,← mul_assoc,show a^6*(a^4)⁻¹ = a^2 by field_simp; ring]

theorem profile (t : ℝ) (h f g : H) :
    let D := dilate (inv_pos.mpr ha)
    (∫ x, dilate ha h x * (heat (t/a^2) f x * heat (t/a^2) g x)) =
      a^2 * (∫ x, h x * (heat t (D f) x * heat t (D g) x)) := by
  intro D
  have he (f : H) : dilate ha (heat t (D f)) = heat (t/a^2) f := by
    unfold D
    rw [heat_dilate,inv_pow,← div_eq_inv_mul,dilate_inv]
  simpa only [he] using product ha h (heat t (D f)) (heat t (D g))

end Critical.Form.Units
