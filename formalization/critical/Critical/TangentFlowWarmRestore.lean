import Critical.TangentFlowWarmMean


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmRestoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem remove_one {z y u : ℝ} (hd : 0 ≤ D) (hs : 0 < s) (hu : 0 ≤ u)
    (hz : |z| ≤ D/s*(1+s*u)^2) (hy : s*|y| ≤ D)
    (hw : |Real.exp (-(s/16)*u)*z-y| ≤ 4*D*(1+u)+s*D*(1+u)^2) :
    |z-Real.exp (-(s/16)*u)*z-(s*y/16)*u| ≤ 10*s*D*(1+u)^2 := by
  let δ := 1-Real.exp (-(s*u/16))
  have h₀ : 0 ≤ s*u := by positivity
  obtain ⟨hp,hq,hr,ht,he⟩ := heat_loss h₀
  change 0 ≤ δ at hp
  change δ ≤ 1 at hq
  change δ ≤ s*u at hr
  change δ*(1+s*u) ≤ 2*(s*u) at ht
  change |δ-s*u/16| ≤ (s*u)^2 at he
  have hh : |δ^2*z| ≤ 4*s*D*(1+u)^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans ?_
    rw [show δ^2*(D/s*(1+s*u)^2) = D/s*(δ*(1+s*u))^2 by ring]
    have hi : δ*(1+s*u) ≤ 2*(s*(1+u)) := ht.trans (by linarith only [hs])
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2)
      (by positivity : 0 ≤ D/s)).trans_eq (by field_simp;ring)
  have hc : |δ*(Real.exp (-(s/16)*u)*z-y)| ≤ 5*s*D*(1+u)^2 := by
    rw [abs_mul,abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left hw hp).trans ?_
    rw [mul_add]
    have h₁ : δ ≤ s*(1+u) := hr.trans (by linarith only [hs])
    exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (mul_le_of_le_one_left (by positivity) hq)).trans_eq (by ring)
  have hf : |(δ-s*u/16)*y| ≤ s*D*(1+u)^2 := by
    rw [abs_mul]
    refine (mul_le_mul he ((le_div_iff₀' hs).mpr hy) (abs_nonneg _) (sq_nonneg _)).trans ?_
    have hi : s*u ≤ s*(1+u) := by linarith only [hs]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hi 2)
      (by positivity : 0 ≤ D/s)).trans_eq (by field_simp;ring)
  rw [show z-Real.exp (-(s/16)*u)*z-(s*y/16)*u =
      δ^2*z + δ*(Real.exp (-(s/16)*u)*z-y) + (δ-s*u/16)*y by
    unfold δ;rw [show -(s/16)*u = -(s*u/16) by ring];ring]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hh hc)) hf).trans_eq (by ring))

/-- The diagonal tangent may be tested with two exterior heat factors. The
raw, unsmoothed price need only pay two factors of the second-order symbol. -/
theorem restore (h : Variation (smooth s f) s s D) (hs : 0 < s) (hu : s ≤ 1)
    (hf : ∀ k, |f k| ≤ D/s*(1+s*frequency k)^2) :
    Variation f s s (4000257*D) := by
  have hd := h.positive
  have hy : s*|f 0| ≤ D := by simpa only [at_origin] using h.scalar
  have he : |s*f 0/16| ≤ D := by
    rw [abs_div,abs_mul,abs_of_pos hs,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    linarith
  let b := s*f 0/16
  let r := f - smooth s f - b • frequency
  have hr : Variation r s s (400000*(10*s*D)/s) := by
    refine Variation.of_raw (by positivity) hs hu ?_
    intro k
    have hu : 0 ≤ frequency k := squareSum_nonneg _
    refine remove_one hd hs hu (hf k) hy ?_
    have hh := h.fourth.test k
    rw [remainder,at_origin] at hh
    change |smooth s f k-f 0| ≤ _
    rw [← sub_add_cancel (smooth s f k-f 0) (TwoLoop.Physical.bowl (tensor (project (smooth s f))) k),
      add_comm]
    exact (abs_add_le _ _).trans (add_le_add
      ((Reading.bowl_bound _ _).trans (by gcongr; exact h.matrix)) hh)
  have hm := (h.add (quadratic he hs.le) hs.le).add hr hs.le
  rw [show smooth s f + b • frequency + r = f by unfold r; abel,
      show D+256*D+400000*(10*s*D)/s = 4000257*D by field_simp;ring] at hm
  exact hm
end Warm

end Critical.Tangent.Cubic
