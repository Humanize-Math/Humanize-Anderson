import Critical.AlarmTrackEquation
import FixedMass.RareCenteredTestedLaplacian

/-! Compact Euclidean test vectors in the moving chart. Both the test
and its scaled bare image are lifted by the same adjoint, even when
the centre varies with the mesh. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

namespace Window
variable (b : Window)

private theorem from_chart {x : UnitTorusL2} {f : EuclideanRealL2}
    (h : @rareTorusRescaling b.L ⟨b.lpos⟩ x = @rareCenteredComplexRestriction b.L ⟨b.lpos⟩ f)
    (hf : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∉ centeredFundamentalCell4 b.L → f y = 0) :
    b.view (torusTranslationIsometry b.z x) = f ∧
    b.view.adjoint f = torusTranslationIsometry b.z x := by
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  have hr : unitTorusL2Conjugation x = x := by
    apply (rareTorusRescaling b.L).injective
    apply Lp.ext
    have hc : ⇑(rareTorusRescaling b.L x) =ᵐ[(volume : Measure (PAMTorus b.L))]
        fun y => (rareCenteredTorusRestriction b.L f y : ℂ) := by
      rw [h]
      exact Complex.ofRealCLM.coeFn_compLpL _
    filter_upwards [rareTorusRescaling_conjugation_coe b.L x,hc] with y hy hy'
    exact hy.trans (by rw [hy',Complex.conj_ofReal])
  have he : b.view (torusTranslationIsometry b.z x) = f := by
    rw [view,chart_apply,← torusTranslationIsometry_symm,LinearIsometryEquiv.symm_apply_apply]
    exact rareCenteredUnitRealification_eq_of_rescaling_restriction b.L x f h hf
  refine ⟨he,?_⟩
  rw [← he]
  exact chart_exact b.z b.L (shift_real _ hr)

theorem probe (k : RareWeakPDETest) (hs : tsupport k.value ⊆ rareCenteredOpenCell b.L) :
    ∃ q : UnitTorusDomain, (q:UnitTorusL2) = b.view.adjoint k.asLp ∧
      b.view q = k.asLp ∧
      b.t • bareDomainOperator 1 q =
        b.view.adjoint (k.negativeLaplacianAsLp + b.t • k.asLp) := by
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  obtain ⟨u,_,hu,h₂⟩ := exists_rareCenteredWeakPDETest_unit_domain b.L 1 zero_lt_one k hs
  have h₀ : ∀ᵐ y ∂(volume : Measure (Coordinates 4)),
      y ∉ centeredFundamentalCell4 b.L → k.asLp y = 0 := by
    filter_upwards [(MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value)] with x hx h'
    refine hx.trans (Classical.byContradiction fun hn => ?_)
    exact h' (rareCenteredOpenCell_subset b.L (hs (subset_tsupport k.value hn)))
  obtain ⟨he,hq⟩ := b.from_chart hu h₀
  refine ⟨relocate b.z u,by rw [relocate_coe,hq],by rw [relocate_coe,he],?_⟩
  let f := k.negativeLaplacianAsLp + b.t • k.asLp
  have hf : ∀ᵐ y ∂(volume : Measure (Coordinates 4)),
      y ∉ centeredFundamentalCell4 b.L → f y = 0 := by
    filter_upwards [h₀,(MemLp.coeFn_toLp _ :
      ⇑k.negativeLaplacianAsLp =ᵐ[volume] k.negativeLaplacian),
      Lp.coeFn_add k.negativeLaplacianAsLp (b.t • k.asLp),Lp.coeFn_smul b.t k.asLp]
      with x hx hx' ha hm h'
    have hder : iteratedFDeriv ℝ 2 k.value x = 0 := by
      refine Classical.byContradiction fun hn => ?_
      apply h'
      apply rareCenteredOpenCell_subset b.L
      apply hs
      exact (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := k.value) 2) hn
    change k.negativeLaplacianAsLp x = k.negativeLaplacian x at hx'
    simp only [f,ha,Pi.add_apply,hm,Pi.smul_apply,hx h',hx',RareWeakPDETest.negativeLaplacian,
      hder,ContinuousMultilinearMap.zero_apply,Finset.sum_const_zero,neg_zero,smul_zero,add_zero]
  have hh : rareTorusRescaling b.L (b.t • bareDomainOperator 1 u) =
      rareCenteredComplexRestriction b.L f := by
    rw [one_div,b.inv_sq] at h₂
    rw [LinearMapClass.map_smul_of_tower]
    exact h₂
  rw [relocate,Graph.bare_ofSource]
  change _ = b.view.adjoint f
  rw [(b.from_chart hh hf).2,LinearMapClass.map_smul_of_tower]

end Window
end Critical.Shield.Alarm

