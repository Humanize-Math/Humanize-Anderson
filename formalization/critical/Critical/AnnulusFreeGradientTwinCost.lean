import Critical.AnnulusFreeGradientTwinPatch

noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass ComplexConjugate
local instance gradientTwinCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 315000

variable {n : ℕ} {N M r θ γ : ℝ}
local notation "α" => UnitTorus
local notation "S" => UnitTorus × UnitTorus
local notation "U" => 256*(1+|M|)*Real.log N*r


theorem twin_cost {κ K H : ℝ} (M : ℝ) (hk : 0 < κ) (hg : 6*κ ≤ γ) :
    ∀ᶠ N in atTop, ∀ {A r : ℝ}, N ≤ A → 0 < r →
      let R := 256*(1+|M|)*Real.log N*r/16
      let c := Real.exp (6*(κ/8)*(R/r))
      1 ≤ c ∧ 2*|K| * H ≤ c ∧ c ≤ Real.exp A ∧ c^8 ≤ Real.exp (γ*(R/r)) := by
  let b := 12*κ*(1+|M|)
  have hb : 0 < b := by unfold b; positivity
  have hh : Tendsto (fun n : ℝ => Real.exp (b*Real.log n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop hb)
  have he := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul b
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),hh.eventually (eventually_ge_atTop (2*|K| * H)),
    he.eventually (gt_mem_nhds zero_lt_one)] with N hN h₁ h₂ A r hA hr R c
  have h₀ := zero_lt_one.trans_le hN
  have hl := Real.log_nonneg hN
  have hui : b*Real.log N ≤ A := by
    change b*(Real.log N/N) < 1 at h₂
    rw [← mul_div_assoc,div_lt_one h₀] at h₂
    exact h₂.le.trans hA
  have heq : c = Real.exp (b*Real.log N) := by
    unfold c R b
    congr 1
    field_simp
    ring
  refine ⟨le_trans ?_ heq.ge,le_trans h₁ heq.ge,heq.le.trans (Real.exp_le_exp.mpr hui),?_⟩
  · exact Real.one_le_exp_iff.mpr (mul_nonneg hb.le hl)
  · unfold c
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    have hr' : 0 ≤ R/r := by unfold R; positivity
    linarith only [mul_le_mul_of_nonneg_right hg hr']

end Critical.Tangent.FreeSum.View
