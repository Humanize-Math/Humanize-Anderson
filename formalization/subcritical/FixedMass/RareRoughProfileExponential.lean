import FixedMass.RareRoughProfileRowBound
import FixedMass.RareRoughProfileKernelDecay

/-! Exponential kernel decay implies bounded rough envelopes and
uniform row and column integrals at the relative radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem rareRoughProfile_poly_mul_exp_le {γ d : ℝ} (hγ : 0 < γ) (hd : 0 ≤ d) :
    (1+d)^16*Real.exp (-(γ*d)) ≤ (max 1 (16/γ))^16 := by
  let A := max 1 (16/γ)
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hc : 1/(γ/16) ≤ A := by
    have h : 1/(γ/16) = 16/γ := by field_simp [hγ.ne']
    rw [h]
    exact le_max_right _ _
  have hδ : 0 < γ/16 := by positivity
  have hAt : 1 ≤ A*(γ/16) := by
    exact (div_le_iff₀ hδ).mp hc
  have hD : 1+d ≤ A*(1+(γ/16)*d) := by
    have hMul := mul_le_mul_of_nonneg_right hAt hd
    rw [one_mul,mul_assoc] at hMul
    calc
      _ ≤ A+(A*(γ/16))*d := add_le_add hA (by simpa only [mul_assoc] using hMul)
      _ = _ := by ring
  have hExp : 1+(γ/16)*d ≤ Real.exp ((γ/16)*d) := by
    linarith only [Real.add_one_le_exp ((γ/16)*d)]
  have hUp := hD.trans (mul_le_mul_of_nonneg_left hExp hA₀)
  have hUp16 := pow_le_pow_left₀ (add_nonneg zero_le_one hd) hUp 16
  rw [mul_pow,← Real.exp_nat_mul,show (16:ℕ)*(γ/16*d) = γ*d by push_cast; ring] at hUp16
  calc
    _ ≤ A^16*Real.exp (γ*d)*Real.exp (-(γ*d)) :=
      mul_le_mul_of_nonneg_right hUp16 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem rareRoughProfile_exp_le_rowWeight {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x y : Coordinates 4) :
    Real.exp (-(γ*(dist x y/η))) ≤ rareRoughRowWeight (16*η/γ) x y := by
  let z := dist x y/(16*η/γ)
  have hz : 0 ≤ z := div_nonneg dist_nonneg (by positivity)
  have he : (16:ℝ)*z = γ*(dist x y/η) := by dsimp only [z]; field_simp [hγ.ne',hη.ne']; ring
  have hExp : 1+z ≤ Real.exp z := by linarith only [Real.add_one_le_exp z]
  have h := pow_le_pow_left₀ (add_nonneg zero_le_one hz) hExp 16
  rw [← Real.exp_nat_mul] at h
  change _ ≤ (1+z)^(-16:ℝ)
  rw [show (-16:ℝ) = -(16:ℕ) by norm_num,Real.rpow_neg (add_nonneg zero_le_one hz),Real.rpow_natCast,
    Real.exp_neg,← he]
  exact (inv_le_inv₀ (Real.exp_pos _) (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one hz) _)).mpr h

theorem exists_rareRoughProfile_exp_row_integral_le {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 < η → ∀ x : Coordinates 4,
      Integrable (fun y : Coordinates 4 ↦ Real.exp (-(γ*(dist x y/η)))) ∧
      (∫ y : Coordinates 4, Real.exp (-(γ*(dist x y/η)))) ≤ C*η^4 := by
  obtain ⟨C,hC,h⟩ := exists_rareRoughRowWeight_integral
  let D := C*(16/γ)^4
  have hD : 0 ≤ D := mul_nonneg hC (pow_nonneg (div_nonneg (by norm_num) hγ.le) _)
  refine ⟨D,hD,?_⟩
  intro η hη x
  obtain ⟨hI,hE⟩ := h (show 0 < 16*η/γ by positivity) x
  have hM : Measurable (fun y : Coordinates 4 ↦ Real.exp (-(γ*(dist x y/η)))) := by fun_prop
  have hDom := rareRoughProfile_exp_le_rowWeight hγ hη x
  have hI' : Integrable (fun y : Coordinates 4 ↦ Real.exp (-(γ*(dist x y/η)))) :=
    hI.mono' hM.aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hDom y)
  exact ⟨hI',(integral_mono hI' hI hDom).trans_eq (hE.trans (by dsimp only [D]; ring))⟩

end FixedMass
