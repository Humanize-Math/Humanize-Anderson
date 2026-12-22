import Critical.TangentFlowGuardMean


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-! Removing the exterior heat factors in the diagonal mean. The linear part
of the scalar heat exponential belongs to the measured quadratic symbol.
The rest is quartic even when the frequency exceeds the heat scale. -/
namespace Warm

def smooth (s : ℝ) (f : F) (k : I) := Real.exp (-(s/16)*frequency k)*f k

theorem at_origin : smooth s f 0 = f 0 := by
  simp [smooth,frequency,periodicFrequency,gridPoint]

theorem quadratic {a : ℝ} (hd : |a| ≤ D) (hs : 0 ≤ s) :
    Variation (a • frequency) s s (256*D) := by
  have hn := (abs_nonneg _).trans hd
  have he : Control frequency 0 := by
    intro ds hds k
    have hu : frequency = (-1:ℝ) • TwoLoop.Physical.bowl 1 := by
      funext i
      simp only [TwoLoop.Physical.bowl,matrixForm_one,Pi.smul_apply,smul_eq_mul,neg_mul,
        one_mul,neg_neg]
      rfl
    rw [hu]
    change |iter ds (fun i => (-1:ℝ)*TwoLoop.Physical.bowl 1 i) k| ≤ _
    simp only [iter_scale,fourth_zero _ ds hds]
    simp
  refine ⟨by positivity,?_,?_,?_⟩
  · simpa [frequency,periodicFrequency,gridPoint] using (show 0 ≤ 256*D by positivity)
  · refine Shield.Method.Vary.Gauge.project_small ?_
    intro k hk
    change frequency k ≤ 128 at hk
    have h₀ : frequency 0 = 0 := by simp [frequency,periodicFrequency,gridPoint]
    rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      h₀,opposite_frequency,show 2*(a*0)-a*frequency k-a*frequency k = -(2*frequency k*a)
        by ring,abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ 2*frequency k from
        mul_nonneg (by norm_num) (squareSum_nonneg _))]
    exact mul_le_mul (by linarith) hd (abs_nonneg _) (by norm_num)
  exact ((he.estimate opposite_frequency).scale a).weaken (by simp; positivity)

theorem heat_loss {x : ℝ} (hx : 0 ≤ x) :
    let τ := Real.exp (-(x/16))
    0 ≤ 1-τ ∧ 1-τ ≤ 1 ∧ 1-τ ≤ x ∧ (1-τ)*(1+x) ≤ 2*x ∧ |1-τ-x/16| ≤ x^2 := by
  let τ := Real.exp (-(x/16))
  have ha : 0 < τ := Real.exp_pos _
  have hb : τ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 1-τ ≤ x/16 := by
    unfold τ
    linarith only [Real.add_one_le_exp (-(x/16))]
  refine ⟨by change 0 ≤ 1-τ;linarith,by change 1-τ ≤ 1;linarith,
    by change 1-τ ≤ x;linarith,?_,?_⟩
  · change (1-τ)*(1+x) ≤ _
    nlinarith only [hc,hx,mul_nonneg ha.le hx]
  have hd : (x/16+1)*τ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/16)) ha.le).trans_eq
      (by unfold τ;rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])
  change |1-τ-x/16| ≤ x^2
  rw [abs_of_nonpos (by linarith only [hc] : 1-τ-x/16 ≤ 0)]
  nlinarith only [hd,mul_le_mul_of_nonneg_right hc (show 0 ≤ x/16 by positivity),sq_nonneg x]
end Warm

end Critical.Tangent.Cubic
