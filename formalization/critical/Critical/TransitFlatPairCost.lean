import Critical.TransitFlatExpansion

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Insertion
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance jumpCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {Φ : UnitTorusOperator}
  {a b : Z → C(UnitTorus,ℝ)} {f g p q : Z → UnitTorusL2} {ρ D H : ℝ}

structure Moments (μ : Measure Z) (Φ : UnitTorusOperator)
    (a b : Z → C(UnitTorus,ℝ)) (f g p q : Z → UnitTorusL2) (ρ D H : ℝ) : Prop where
  mask : LayerMoment μ Φ b a p q (ρ*D) H
  pre : LayerMoment μ Φ a 0 (diff ρ p f) q D H
  post : LayerMoment μ Φ a 0 f (diff ρ q g) D H

theorem Moments.change (h : Moments μ Φ a b f g p q ρ D H)
    (hρ : 0 < ρ) (M t : ℝ) :
    let L := insertCLM M t Φ
    |∫ z, pair L (b z) (p z) (q z) - pair L (a z) (f z) (g z) ∂μ| ≤
      ρ * (|M/t| *(9*D*H)) := by
  intro L
  obtain ⟨A,hA,h₁,h₁'⟩ := layer h.mask M t
  obtain ⟨B,hB,h₂,h₂'⟩ := single h.pre M t
  obtain ⟨C,hC,h₃,h₃'⟩ := single h.post M t
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hA.add ((hB.add hC).const_mul ρ)) ?_).trans ?_
  · filter_upwards [h₁,h₂,h₃] with z h₁ h₂ h₃
    have hu : p z - f z = ρ • diff ρ p f z := (smul_inv_smul₀ hρ.ne' _).symm
    have hv : q z - g z = ρ • diff ρ q g z := (smul_inv_smul₀ hρ.ne' _).symm
    rw [Real.norm_eq_abs,expand _ _ _ _ _ _ _ _ _ hu hv]
    refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
    rw [abs_mul,abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₂ h₃)) hρ.le
  rw [integral_add' hA ((hB.add hC).const_mul ρ),integral_const_mul,integral_add' hB hC]
  exact (add_le_add h₁' (mul_le_mul_of_nonneg_left (add_le_add h₂' h₃') hρ.le)).trans_eq (by ring)

end Critical.Shield.Method.Vary.Gauge.Insertion
