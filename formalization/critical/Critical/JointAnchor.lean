import Critical.JointMatrix
import Critical.JointCenter

/-! Uniform comparison of the two frozen-mask mass responses. Both
inverses act on the same Hamiltonian. The gap compensates for the time
singularity of the difference of the two screening operators. -/
noncomputable section
namespace Critical.Readout.Schedule
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

private theorem perturbation {A : Hamiltonian} {V W R T : Operator} {D E : ℝ}
    (hr : IsDomainInverse (A + V.toLinearMap.comp UnitTorusDomain.subtype) R)
    (ht : IsDomainInverse (A + W.toLinearMap.comp UnitTorusDomain.subtype) T)
    (hb : ‖R‖ ≤ D) (hc : ‖T‖ ≤ D) (hd : ‖W-V‖ ≤ E) :
    |‖R zeroMode‖^2 - ‖T zeroMode‖^2| ≤ D * (E * D) * (2*D) := by
  have hr' := (R.le_opNorm zeroMode).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have ht' := (T.le_opNorm zeroMode).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [zeroMode_unit,mul_one] at hr' ht'
  have hD := (norm_nonneg _).trans hb
  have hE := (norm_nonneg _).trans hd
  let u : UnitTorusDomain := ⟨T zeroMode,ht.inDomain _⟩
  have hi : R zeroMode - T zeroMode = R ((W-V) (T zeroMode)) := by
    have he : (W-V) (T zeroMode) =
        (A + W.toLinearMap.comp UnitTorusDomain.subtype) u -
          (A + V.toLinearMap.comp UnitTorusDomain.subtype) u := by
      rw [LinearMap.add_apply,LinearMap.add_apply,add_sub_add_left_eq_sub]
      rfl
    rw [he,show (A + W.toLinearMap.comp UnitTorusDomain.subtype) u = zeroMode from
      ht.apply_inverse _,map_sub,hr.inverse_apply]
  rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul ?_ (by linarith only [hr',ht']) (by positivity) (by positivity)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [hi]
  exact (R.le_opNorm _).trans (mul_le_mul hb
    (((W-V).le_opNorm _).trans (mul_le_mul hd ht' (norm_nonneg _) hE)) (norm_nonneg _) hD)

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

private theorem square_integrable {R : Z → Operator} (hm : Measurable R)
    {D : ℝ} (hb : ∀ z, ‖R z‖ ≤ D) :
    Integrable (fun z => ‖R z zeroMode‖^2) μ := by
  refine (integrable_const (D^2)).mono'
    (((hm.apply_continuousLinearMap zeroMode).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((R z).le_opNorm zeroMode).trans (by rw [zeroMode_unit,mul_one]; exact hb z)) _

variable {c : ℝ} (s : Schedule c) (j : ℕ)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

def frozen (A : Hamiltonian) : Hamiltonian :=
  A + (Screen.corr (matrixHeat G hG) ((s.d j)^2)).toLinearMap.comp UnitTorusDomain.subtype

theorem frozen_change {A : Z → Hamiltonian} {ε η : ℝ} (he : 0 ≤ ε)
    (h : matrixCube G ε) (hp : 0 < η) {R T : Z → Operator}
    (hm : Measurable R) (hn : Measurable T)
    (hr : ∀ z, IsDomainInverse (s.physicalOrigin j (A z)) (R z))
    (ht : ∀ z, IsDomainInverse (s.frozen j hG (A z)) (T z))
    (hb : ∀ z, ‖R z‖ ≤ (s.d j)^2/η) (hc : ∀ z, ‖T z‖ ≤ (s.d j)^2/η) :
    |(s.data j).K⁻¹^2 * (∫ z, ‖R z zeroMode‖^2 ∂μ) -
      (s.data j).K⁻¹^2 * (∫ z, ‖T z zeroMode‖^2 ∂μ)| ≤ 512*ε/η^3 := by
  let t := (s.d j)^2
  have h₀ : 0 < t := sq_pos_of_pos (s.hd j)
  have h₁ := Screen.corr_matrix_norm hG he h h₀
  have hh : |(∫ z, ‖R z zeroMode‖^2 ∂μ) - (∫ z, ‖T z zeroMode‖^2 ∂μ)| ≤
      t/η * (64*ε/t * (t/η)) * (2*(t/η)) := by
    rw [← integral_sub (square_integrable μ hm hb) (square_integrable μ hn hc),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := t/η * (64*ε/t * (t/η)) * (2*(t/η)))
      (ae_of_all _ fun z => ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact perturbation (hr z) (ht z) (hb z) (hc z) h₁
  have hk : t/2 ≤ (s.data j).K := (s.kernel_range j).1
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have ha := inv_anti₀ (half_pos h₀) hk
  exact (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr ((half_pos h₀).le.trans hk)) ha 2)
    hh (abs_nonneg _) (sq_nonneg _)).trans_eq (by field_simp; ring)

end Critical.Readout.Schedule

