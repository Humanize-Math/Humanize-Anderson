import Critical.PairSourceShift

/-! A scale-recursion inequality for the first heat difference.
It does not require the function being smoothed to be even. -/
noncomputable section
namespace Critical.RelativeHeat
open Filter MeasureTheory Set PAM4D
open scoped BigOperators
set_option maxHeartbeats 850000

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

variable {R : ℝ} {F G : Rel (n := n) (L := L) → ℂ}

local notation "X" => Rel (n := n) (L := L)

def bill (R : ℝ) (F : X → ℂ) := ∫ x, uvScaledExteriorWeight R 8 x * ‖F x‖

def shift (z : X) (F : X → ℂ) (x : X) := F (x-z)
def jump (F : X → ℂ) (z : X) (x : X) := F (x-z) - F x
def second (F : X → ℂ) (z : X) (x : X) := F (x-z) + F (x+z) - 2*F x

theorem shift_i (hF : Integrable F) (z : X) : Integrable (shift z F) := by
  have hp : MeasurePreserving (MeasurableEquiv.addLeft (-z)) :=
    volume_preserving_pi (fun j ↦ measurePreserving_add_left volume ((-z) j))
  simpa only [shift,Function.comp_def,MeasurableEquiv.coe_addLeft,neg_add_eq_sub]
    using (hp.integrable_comp hF.aestronglyMeasurable).mpr hF

theorem second_i (hF : Integrable F) (z : X) : Integrable (second F z) := by
  have hg : Integrable (fun x => F (x+z)) := by
    simp_rw [← sub_neg_eq_add]
    exact shift_i hF (-z)
  exact ((shift_i hF z).add hg).sub (hF.const_mul 2)

theorem weighted_i (hR : 0 < R) (hF : Integrable F) (y : X) :
    Integrable (fun x => uvScaledExteriorWeight R 8 (x+y)*‖F x‖) := by
  obtain ⟨B,hB⟩ := exteriorWeight_bounded (n := n) (L := L) R 8
  have hc : Continuous (fun x => uvScaledExteriorWeight R 8 (x+y)) :=
    (uvScaledExteriorWeight_continuous R 8 L).comp (continuous_id.add continuous_const)
  refine (hF.norm.const_mul B).mono' (hc.aestronglyMeasurable.mul hF.norm.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 _))
    (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

theorem bill_shift (hR : 0 < R) (hF : Integrable F) (z : X) :
    bill R (shift z F) ≤ uvScaledExteriorWeight R 8 z * bill R F := by
  have hp : MeasurePreserving (MeasurableEquiv.addLeft z) :=
    volume_preserving_pi (fun j ↦ measurePreserving_add_left volume (z j))
  let w := uvScaledExteriorWeight (n := n) (L := L) R 8
  have hs : bill R (shift z F) = ∫ x, w (x+z) * ‖F x‖ := by
    have h := hp.integral_comp' (fun x ↦ w x * ‖F (x-z)‖)
    change (∫ x, w (z+x) * ‖F (z+x-z)‖) = bill R (shift z F) at h
    simpa only [add_comm z,add_sub_cancel_right] using h.symm
  have hi : Integrable (fun x => w x * ‖F x‖) := by
    simpa only [add_zero] using weighted_i hR hF 0
  rw [hs,bill,← integral_const_mul]
  refine integral_mono (weighted_i hR hF z) (hi.const_mul _) fun x => ?_
  rw [← mul_assoc,mul_comm (w z)]
  exact mul_le_mul_of_nonneg_right (uvScaledExteriorWeight_add hR 8 x z) (norm_nonneg _)

theorem bill_sub (hR : 0 < R) (hF : Integrable F) (hG : Integrable G) :
    bill R (fun x => F x - G x) ≤ bill R F + bill R G := by
  let w := uvScaledExteriorWeight (n := n) (L := L) R 8
  have hi {T : X → ℂ} (ht : Integrable T) : Integrable (fun x => w x*‖T x‖) := by
    simpa only [add_zero] using weighted_i hR ht 0
  rw [bill,bill,bill,← integral_add (hi hF) (hi hG)]
  refine integral_mono (hi (hF.sub hG)) ((hi hF).add (hi hG)) fun x => ?_
  simp only [Pi.add_apply,Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 _))

theorem double_jump (hR : 0 < R) (hF : Integrable F) (z : X) :
    2 * bill R (jump F z) ≤ bill R (jump F (z+z)) +
      uvScaledExteriorWeight R 8 z * bill R (second F z) := by
  have h := bill_sub (F := jump F (z+z)) hR (by exact (shift_i hF (z+z)).sub hF)
    (shift_i (second_i hF z) z)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add (le_refl _) (bill_shift hR (second_i hF z) z)))
  rw [bill,bill,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : jump F (z+z) x - shift z (second F z) x = 2*jump F z x := by
    simp only [jump,shift,second,sub_add_cancel,sub_add_eq_sub_sub]
    ring
  rw [he,norm_mul,show ‖(2 : ℂ)‖ = 2 by simp,mul_left_comm]

end Critical.RelativeHeat
