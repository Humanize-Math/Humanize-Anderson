import Critical.ScalarRank

/-! A dominated cost can be transferred without any independence
assumption on the ratio of the two random jumps. The scalar chosen
below is the ratio of their integrals, after fixing a single cell. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

private theorem combine_scale {x y v : ℝ} (hy : 0 ≤ y) (hv : 0 < v) (hle : y ≤ v*x) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ v ∧ y = u*x := by
  by_cases hx : 0 < x
  · exact ⟨y/x,div_nonneg hy hx.le,(div_le_iff₀ hx).mpr hle,(div_mul_cancel₀ _ hx.ne').symm⟩
  have he := hle.trans (mul_nonpos_of_nonneg_of_nonpos hv.le (not_lt.mp hx))
  exact ⟨0,le_rfl,hv.le,by rw [zero_mul]; exact he.antisymm hy⟩

theorem SiteAverage.dominated {x y G ε v : ℝ} (p : SiteAverage x G ε)
    (hy : 0 ≤ y) (hv : 0 < v) (hle : y ≤ v*x) (he : 0 ≤ ε) :
    Nonempty (SiteAverage y (v*G) (v*ε)) := by
  letI := p.space
  obtain ⟨u,hu,hl,h⟩ := combine_scale hy hv hle
  refine ⟨{ p with
    J := fun z t => u*p.J z t
    G := fun z t => v*p.G z t
    M := u*p.M
    nonnegative := mul_nonneg hu p.nonnegative
    measurable := measurable_const.mul p.measurable
    crude := fun z t => ⟨mul_nonneg hu (p.crude z t).1,
      mul_le_mul_of_nonneg_left (p.crude z t).2 hu⟩
    integrable := ?_
    sign := fun z t => mul_nonneg hv.le (p.sign z t)
    source := ?_
    reference := ?_
    good := fun z t hz => (p.good z t hz).some.scale hu hl (p.sign z t)
    total := ?_ }⟩
  · simp_rw [mul_left_comm _ v]
    exact p.integrable.const_mul v
  · rw [h]
    conv_lhs => rw [p.source]
    simp_rw [mul_left_comm _ u,integral_const_mul]
  · conv_lhs => rw [p.reference]
    simp_rw [mul_left_comm _ v,integral_const_mul]
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left p.total hu).trans
      (mul_le_mul_of_nonneg_right hl he))
    exact le_of_eq (by ring)

end Critical
