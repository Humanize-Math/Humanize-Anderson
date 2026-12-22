import Critical.TransitArcCellTail
import Critical.OriginTouchRemainder

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellApproxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellApproxTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def approxFee (J C τ : ℝ) := J+J*τ+2*C/τ

theorem Approximable.rapid (hq : Approximable Q w J C κ τ) (hw : 0 < w)
    (hj : 0 ≤ J) (hc : 0 ≤ C) (ht : 0 < τ) (hk : 0 < κ) (hn : ‖Q‖ ≤ w^2*J) :
    Rapid Q w (approxFee J C τ) (κ/2) := by
  intro x f hf R
  let e := Real.exp (-(κ/2*(R/w)))
  have hp : 0 < e := Real.exp_pos _
  change ‖tailPart x R (Q f)‖ ≤ w^2*approxFee J C τ*e*‖f‖
  rcases le_total R 0 with hR|hR
  · have he : 1 ≤ e := Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (div_nonpos_of_nonpos_of_nonneg hR hw.le)))
    refine (tailPart_norm _ _ _).trans (((Q.le_of_opNorm_le hn _)).trans ?_)
    have ha : J ≤ approxFee J C τ := by
      unfold approxFee; exact (le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (hj.trans ha)) he)) (norm_nonneg _)
  have he : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he' : Real.exp (-(κ*(R/w))) = e^2 := by
    unfold e
    rw [sq,← Real.exp_add]
    congr 1
    ring
  obtain ⟨S₀,S₁,d,h₀,h₁,hd,hq'⟩ := hq (τ*e) (by positivity)
    (mul_le_of_le_one_right ht.le he)
  refine (tailPart_approx x R d (Q f) (S₁ f) (S₀ f)).trans ?_
  have h₂ := add_le_add (h₁ hf R) (h₀ hf R)
  rw [he'] at h₂
  refine (add_le_add (hq' f) (mul_le_mul hd h₂
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))).trans ?_
  refine le_trans (b := w^2*(J*τ+2*C/τ)*e*‖f‖) (le_of_eq ?_) ?_
  · field_simp
    ring
  have ha : J*τ+2*C/τ ≤ approxFee J C τ := by
    unfold approxFee; exact add_le_add (le_add_of_nonneg_left hj) le_rfl
  gcongr

end Residual
end Critical.Trajectory.FirstContact.Outer
