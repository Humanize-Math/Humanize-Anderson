import Critical.TangentThermalAxes
import Critical.TangentThermalVariation
import Critical.TangentFlowWarmMean


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance tangentThermalRestoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

namespace Warm


private theorem keep_one {z y u : ℝ} (hd : 0 ≤ D) (hs : 0 < s) (hu : 0 ≤ u)
    (hy : s*|y| ≤ D)
    (hw : |Real.exp (-(s/16)*u)*z-y| ≤ 4*D*(1+u)+s*D*(1+u)^2) :
    Real.exp (-(s/16)*u)*|z-Real.exp (-(s/16)*u)*z-(s*y/16)*u| ≤
      2*(s*D)*(1+u)^2 := by
  let x := s*u/16
  let p := Real.exp (-x)
  have hx : 0 ≤ x := by unfold x; positivity
  have hp : 0 < p := Real.exp_pos _
  have hq : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hk : 1-p ≤ x := by unfold p; linarith only [Real.add_one_le_exp (-x)]
  have he : |1-p-x*p| ≤ x^2 := by
    have hu : (x+1)*p ≤ 1 := (mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp x) hp.le).trans_eq (by unfold p;rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])
    rw [abs_of_nonneg (by linarith only [hu] : 0 ≤ 1-p-x*p)]
    linarith only [mul_le_mul_of_nonneg_left hk hx,hk]
  rw [show -(s/16)*u = -x by unfold x;ring] at hw ⊢
  have h₀ : |(1-p)*(p*z-y)| ≤ s*D*(1+u)^2/4 + s*D*(1+u)^2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hq)]
    refine (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hq)).trans ?_
    rw [mul_add]
    have hi : 1-p ≤ s*(1+u)/16 := hk.trans (by unfold x; linarith only [hs])
    exact (add_le_add (mul_le_mul_of_nonneg_right hi (by positivity))
      (mul_le_of_le_one_left (by positivity) (sub_le_self _ hp.le))).trans_eq (by ring)
  have h₁ : |(1-p-x*p)*y| ≤ s*D*(1+u)^2/256 := by
    rw [abs_mul]
    refine (mul_le_mul he ((le_div_iff₀' hs).mpr hy) (abs_nonneg _) (sq_nonneg _)).trans ?_
    have hi : x ≤ s*(1+u)/16 := by unfold x; linarith only [hs]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hi 2)
      (by positivity : 0 ≤ D/s)).trans_eq (by field_simp;ring)
  change p * |z-p*z-(s*y/16)*u| ≤ _
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,
    show p*(z-p*z-(s*y/16)*u) = (1-p)*(p*z-y)+(1-p-x*p)*y by unfold x; ring]
  exact (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans (by
    linarith only [mul_nonneg (mul_nonneg hs.le hd) (sq_nonneg (1+u))]))

private theorem residual_cost (hs : 0 < s) (hu : s ≤ 1) (hd : 0 ≤ D) (hz : f 0 = 0)
    (hf : ∀ k, Thermal.damp s k * |f k| ≤ 2*(s*D)*(1+frequency k)^2) :
    ThermalVariation f s s (4000000*D) := by
  have hp := Thermal.projected hs hu (mul_nonneg hs.le hd) hz hf
  refine ⟨by positivity,by rw [hz,abs_zero,mul_zero];positivity,?_,⟨by positivity,?_⟩⟩
  · linarith only [hp,mul_le_of_le_one_left hd hu,hd]
  intro k
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  have hb : 1+frequency k ≤ (1+frequency k)^2 := by nlinarith
  have he : 4*‖project f‖*(1+frequency k) ≤ 4*(600000*(s*D))*(1+frequency k)^2 :=
    mul_le_mul (by gcongr) hb (by positivity) (by positivity)
  rw [remainder,hz,sub_zero]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Thermal.pos s k).le).trans ?_
  rw [mul_add]
  refine (add_le_add (hf k) ((mul_le_of_le_one_left (abs_nonneg _)
    (Thermal.le_one hs.le k)).trans ((Reading.bowl_bound _ _).trans he))).trans ?_
  linarith only [mul_nonneg (mul_nonneg hs.le hd) (sq_nonneg (1+frequency k))]

/-- At the higher end only the residual is heat-weighted. The scalar and
the ten kinetic entries are still the actual unsmoothed measurements. -/
theorem restore_thermal (h : Variation (smooth s f) s s D) (hs : 0 < s) (hu : s ≤ 1) :
    ThermalVariation f s s (4000257*D) := by
  have hd := h.positive
  have hy : s*|f 0| ≤ D := by simpa only [at_origin] using h.scalar
  have he : |s*f 0/16| ≤ D := by
    rw [abs_div,abs_mul,abs_of_pos hs,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    linarith
  let b := s*f 0/16
  let r := f - smooth s f - b • frequency
  have hr : ThermalVariation r s s (4000000*D) := by
    refine residual_cost hs hu hd ?_ ?_
    · simp [r,at_origin,frequency,periodicFrequency,gridPoint]
    intro k
    have hu : 0 ≤ frequency k := squareSum_nonneg _
    refine keep_one hd hs hu hy ?_
    have hh := h.fourth.test k
    rw [remainder,at_origin] at hh
    change |smooth s f k-f 0| ≤ _
    rw [← sub_add_cancel (smooth s f k-f 0) (TwoLoop.Physical.bowl (tensor (project (smooth s f))) k),
      add_comm]
    exact (abs_add_le _ _).trans (add_le_add
      ((Reading.bowl_bound _ _).trans (by gcongr; exact h.matrix)) hh)
  have hm := ((h.thermal hs.le).add ((quadratic he hs.le).thermal hs.le) hs.le).add hr hs.le
  rw [show smooth s f + b • frequency + r = f by unfold r; abel,
      show D+256*D+4000000*D = 4000257*D by ring] at hm
  exact hm
end Warm

end Critical.Tangent.Cubic


