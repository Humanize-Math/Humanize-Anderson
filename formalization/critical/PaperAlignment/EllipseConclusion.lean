import PaperAlignment.EllipseShapeFormula
import PaperAlignment.EllipseStrict
import PaperAlignment.ShapeIntroduction

/-! The two-plane dilation has a strictly positive scalar shift and
opposite angular responses. At fixed raw parameter its limit is singular
to the radial one, and subtracting the shift restores equality. -/
noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Single
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

theorem deformation (φ : UnitTorusMollifier) (hr : radial φ) {a : ℝ} (ha : 1 < a) :
    let ψ := deform φ (zero_lt_one.trans ha)
    0 < correction ψ - correction φ ∧
    correction ψ - correction φ = (1/2:ℝ) *
      ((a^2*Real.log (a^2) - (a⁻¹)^2*Real.log ((a⁻¹)^2))/(a^2-(a⁻¹)^2) - 1) ∧
    0 < angleSum φ ψ 0 1 ∧ angleSum φ ψ 2 3 = - angleSum φ ψ 0 1 ∧
    angleSum φ ψ 2 3 < 0 := by
  intro ψ
  obtain ⟨hb,ho,he⟩ := ellipse_order ha
  obtain ⟨hv,hp⟩ := log_average hb ho he
  have hc := correction_diff φ hr (zero_lt_one.trans ha)
  have hg : 0 < angleSum φ ψ 0 1 := by
    unfold ψ
    rw [angle_diff φ hr]
    exact mul_pos (by positivity) (angle_excess hb ho)
  have hs := angle_opposite φ ψ
  exact ⟨hp.trans_eq hc.symm, hc.trans hv, hg, hs, hs.trans_lt (neg_neg_of_pos hg)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Y : Type*} [MeasurableSpace Y] {Q : ProbabilityMeasure Y}

theorem deformed_laws (φ : UnitTorusMollifier) (hr : radial φ) {a : ℝ} (ha : 1 < a)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) (u m n : ℝ) :
    let ψ := deform φ (zero_lt_one.trans ha)
    let Δ := correction ψ - correction φ
    (laws φ W u m : Measure Fourier) ⟂ₘ (laws ψ V u n : Measure Fourier) ∧
    laws φ W u m = laws ψ V (u-Δ) m ∧
    ∀ t : ℝ, 0 < t →
      (orderLaw t (laws φ W u m) : Measure Fourier) ⟂ₘ
        (orderLaw t (laws ψ V u n) : Measure Fourier) ∧
      orderLaw t (laws φ W u m) = orderLaw t (laws ψ V (u-Δ) m) := by
  intro ψ Δ
  have hp : 0 < correction ψ - correction φ := (deformation φ hr ha).1
  have he : (u+correction φ,m) ≠ (u+correction ψ,n) := by
    intro eq
    linarith only [hp,(Prod.mk.inj eq).1]
  have hf := raw_joint φ ψ W V u u m n
  have hδ : u+correction φ = u-Δ+correction ψ := by unfold Δ; ring
  have hall := (raw_joint φ ψ W V u (u-Δ) m m).1.mpr ⟨hδ,rfl⟩
  exact ⟨hf.2.1 he, hall, fun t ht => ⟨(hf.2.2 t ht).2 he, congrArg (orderLaw t) hall⟩⟩

end Critical.Shape.Ellipse
end
