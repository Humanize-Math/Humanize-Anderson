import Critical.TransitArcCellApprox

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellChordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellChordTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
local notation "Z₀" => Tape 0
variable {R : ℝ} {x y : UnitTorus} {T₀ : Ω → Z₀}
variable {V S W : Z₀ → Op}


variable {S₀ S₁ Q : Op} {d h τ J : ℝ}

variable {S₂ : Op} {K : H → H} {U₀ : ℝ}

theorem cell_shift_norm (hd : d ≠ 0) (hl : 0 ≤ L) (hn : ‖S₁‖ ≤ w^2*J)
    (he : ∀ f : H, (d:ℂ) • (S₁ f - S₀ f) = S₁ (K f))
    (hk : ∀ f : H, ‖K f‖ ≤ L*‖f‖) :
    ‖S₁-S₀‖ ≤ (1/|d|)*(w^2*J*L) := by
  have hj := (norm_nonneg _).trans hn
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [ContinuousLinearMap.sub_apply,one_div,mul_assoc,le_inv_mul_iff₀ (abs_pos.mpr hd),
    ← Real.norm_eq_abs,← Complex.norm_real,← norm_smul,he,mul_assoc]
  exact (S₁.le_of_opNorm_le hn _).trans (mul_le_mul_of_nonneg_left (hk _) hj)

theorem chord_approx (hd : d ≠ 0) (hj : 0 ≤ J) (hl : 0 ≤ L)
    (hn : ‖S₁‖ ≤ w^2*J) (hk : ∀ f : H, ‖K f‖ ≤ L*‖f‖)
    (he : ∀ f : H, (d:ℂ) • (S₁ f - S₀ f) = S₁ (K f))
    (hr : Rapid S₀ w C κ) (hs : Rapid S₁ w C κ)
    (hh : ∀ h : ℝ, 0 < h → h ≤ τ → ∃ S₂ : Op, Rapid S₂ w C κ ∧ ‖S₂‖ ≤ w^2*J ∧
      ∀ f : H, ((h⁻¹:ℝ):ℂ) • (S₂ f - S₀ f) = S₂ (K f)) :
    Approximable ((d:ℂ) • (S₁-S₀)) w (2*J*L^2) C κ τ := by
  intro h hp hu
  by_cases hh' : |d| ≤ 1/h
  · refine ⟨S₀,S₁,d,hr,hs,hh',fun f => ?_⟩
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,sub_self,norm_zero]
    positivity
  obtain ⟨S₂,hr',hn',he'⟩ := hh h hp hu
  have hj' := cell_shift_norm hd hl hn he hk
  have hk' := cell_shift_norm (inv_ne_zero hp.ne') hl hn' he' hk
  rw [abs_inv,abs_of_pos hp,one_div,inv_inv] at hk'
  have hu' : 1/|d| ≤ h := by
    rw [div_le_iff₀ (abs_pos.mpr hd),mul_comm]
    exact (div_le_iff₀ hp).mp (le_of_not_ge hh')
  have hm : ‖S₁-S₂‖ ≤ h*(w^2*J*L)+h*(w^2*J*L) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ S₀ _).trans ?_
    rw [norm_sub_rev S₀ S₂]
    exact add_le_add (hj'.trans (mul_le_mul_of_nonneg_right hu' (by positivity))) hk'
  refine ⟨S₀,S₂,h⁻¹,hr,hr',by rw [abs_inv,abs_of_pos hp,one_div],fun f => ?_⟩
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,he,he',
    ← ContinuousLinearMap.sub_apply]
  exact ((S₁-S₂).le_of_opNorm_le hm _).trans
    ((mul_le_mul_of_nonneg_left (hk f) (by positivity)).trans_eq (by ring))

end Residual
end Critical.Trajectory.FirstContact.Outer
