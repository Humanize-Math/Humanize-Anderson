import Critical.AlarmTestingScale

/-! The screened correction on a compact test, transported back from the
moving chart. Only the test is required to be real. This is strong L²
convergence in the varying coordinates, before testing the output. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

namespace Window
variable (b : Window)

theorem real_test (k : RareWeakPDETest) (hs : tsupport k.value ⊆ rareCenteredOpenCell b.L) :
    unitTorusL2Conjugation (b.view.adjoint k.asLp) = b.view.adjoint k.asLp ∧
    b.view (b.view.adjoint k.asLp) = k.asLp := by
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  obtain ⟨u,hr,hu,_⟩ := exists_rareCenteredWeakPDETest_unit_domain b.L 1 zero_lt_one k hs
  have he : b.view (torusTranslationIsometry b.z u) = k.asLp := by
    rw [view,chart_apply,← torusTranslationIsometry_symm,LinearIsometryEquiv.symm_apply_apply]
    apply rareCenteredUnitRealification_eq_of_rescaling_restriction b.L u k.asLp hu
    filter_upwards [(MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value)] with x hx h'
    refine hx.trans (Classical.byContradiction fun hn => ?_)
    exact h' (rareCenteredOpenCell_subset b.L (hs (subset_tsupport k.value hn)))
  have ht := shift_real b.z hr
  have hh : b.view.adjoint k.asLp = torusTranslationIsometry b.z u := by
    rw [← he]
    exact chart_exact b.z b.L ht
  rw [hh]
  exact ⟨ht,he⟩

private theorem free_real {s : ℝ} (hs : 0 < s) {u : UnitTorusL2}
    (hu : unitTorusL2Conjugation u = u) :
    unitTorusL2Conjugation (freeCorrection 1 s zero_lt_one hs u) =
      freeCorrection 1 s zero_lt_one hs u := by
  let e := (torusOperatorFourierBasis 1).repr
  have he (f : UnitTorusL2) (k : Grid 4) :
      e (unitTorusL2Conjugation f) k = conj (e f (-k)) := by
    unfold e
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
      unitTorusL2Conjugation_mode,neg_neg]
  apply e.injective
  ext j
  rw [he]
  have hi := he u j
  rw [hu] at hi
  unfold e at *
  rw [freeCorrection_repr,freeCorrection_repr,map_mul,Complex.conj_ofReal,← hi]
  have hi' : massiveFrequency 1 (-j) = massiveFrequency 1 j := by
    simp only [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
      Int.cast_neg,mul_neg,neg_mul,neg_sq]
  rw [hi']

theorem corr_lift {s : ℝ} (hs : 0 < s) {u : UnitTorusL2}
    (hu : unitTorusL2Conjugation u = u) :
    letI : Fact (0 < b.L) := ⟨b.lpos⟩
    b.t • freeCorrection 1 s zero_lt_one hs u =
      b.view.adjoint (rareCenteredRealize
        (rareTorusCorrection b.L (1/b.L^2) (b.L^2*s)
          (div_pos zero_lt_one (sq_pos_of_pos b.lpos))
          (mul_pos (sq_pos_of_pos b.lpos) hs)) (b.view u)) := by
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  have hx : b.view.adjoint (b.view (freeCorrection 1 s zero_lt_one hs u)) =
      freeCorrection 1 s zero_lt_one hs u := chart_exact b.z b.L (free_real hs hu)
  have he : rareCenteredRealize
        (rareTorusCorrection b.L (1/b.L^2) (b.L^2*s)
          (div_pos zero_lt_one (sq_pos_of_pos b.lpos))
          (mul_pos (sq_pos_of_pos b.lpos) hs)) (b.view u) =
      b.t • b.view (freeCorrection 1 s zero_lt_one hs u) := by
    rw [view,chart_apply,chart_apply,rareCenteredUnitRealification_apply_realize b.L _ _
      (shift_real _ hu),rareTorusCorrection_rescale,shift_free,b.inv_sq]
    let E := centeredTorusL2Embedding b.L
    let R := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus b.L))
    let y := rareTorusRescaling b.L (torusTranslationIsometry (-b.z)
      (freeCorrection 1 s zero_lt_one hs u))
    change E (R (b.t • y)) = b.t • E (R y)
    rw [map_smul,map_smul]
  rw [he,map_smul,hx]

end Window
end Critical.Shield.Alarm

