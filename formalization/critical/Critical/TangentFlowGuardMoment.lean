import Critical.TangentFlowJumpTerms
import Critical.AnnulusEvenCap


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Discard
open Even

variable [IsProbabilityMeasure μ] {X Y Z : Random Ω} {B L : ℝ}

theorem bounded_mean (h : ∀ z, ‖X z‖ ≤ B) : ‖avg μ X‖ ≤ B := by
  simpa [avg] using norm_integral_le_of_norm_le_const (μ := μ) (f := X) (.of_forall h)

omit [IsProbabilityMeasure μ] in
theorem weighted (h : Capped μ 1 X L) (hb : 0 ≤ B) (hy : ∀ z, ‖Y z‖ ≤ B) :
    Capped μ 1 (X*Y) (B*L) := by
  refine h.weighted hb (.of_forall fun z => ?_)
  rw [Pi.mul_apply,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hy z) (norm_nonneg _)

theorem pair_bound (h : Capped μ 1 X L) (hb : 0 ≤ B) (hy : ∀ z, ‖Y z‖ ≤ B) :
    ‖pair μ X Y‖ ≤ 2*B*L := by
  rw [pair]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add ((weighted h hb hy).mean (by decide)) (mul_le_mul
    (h.mean (by decide)) (bounded_mean hy) (norm_nonneg _) h.pos)).trans_eq (by ring)

theorem triple_bound (h : Capped μ 1 X L) (hb : 0 ≤ B)
    (hy : ∀ z, ‖Y z‖ ≤ B) (hz : ∀ z, ‖Z z‖ ≤ B) :
    ‖triple μ X Y Z‖ ≤ 6*B^2*L := by
  have hw : ‖avg μ (Y*Z)‖ ≤ B*B := by
    refine bounded_mean fun z => ?_
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hy z) (hz z) (norm_nonneg _) hb
  have hxy := weighted h hb hy
  have hxz := weighted h hb hz
  have hX : ‖avg μ X‖ ≤ L := h.mean (by decide)
  have hY := bounded_mean (μ:=μ) hy
  have hZ := bounded_mean (μ:=μ) hz
  have hL := h.pos
  have h₁ : ‖avg μ (X*Y*Z)‖ ≤ B*(B*L) := (weighted hxy hb hz).mean (by decide)
  have h₂ : ‖avg μ (X*Y)*avg μ Z‖ ≤ B*L*B := by
    rw [norm_mul]
    exact mul_le_mul (hxy.mean (by decide)) hZ (norm_nonneg _) (by positivity)
  have h₃ : ‖avg μ (X*Z)*avg μ Y‖ ≤ B*L*B := by
    rw [norm_mul]
    exact mul_le_mul (hxz.mean (by decide)) hY (norm_nonneg _) (by positivity)
  have h₄ : ‖avg μ (Y*Z)*avg μ X‖ ≤ B*B*L := by
    rw [norm_mul]
    exact mul_le_mul hw hX (norm_nonneg _) (by positivity)
  have h₅ : ‖2*avg μ X*avg μ Y*avg μ Z‖ ≤ 2*L*B*B := by
    simp only [norm_mul,Complex.norm_ofNat]
    gcongr
  rw [triple]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅).trans_eq ?_
  ring

end Discard

end Critical.Tangent.Cubic
