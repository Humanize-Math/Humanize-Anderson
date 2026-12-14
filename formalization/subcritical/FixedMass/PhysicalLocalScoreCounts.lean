import FixedMass.PhysicalCoupledActivationTree

/-! The finite physical score is measurable and bounded by the geometric
weighted rare count of the corresponding marginal history. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalLocalScoreCounts_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

private theorem measurable_screeningEnergy_at_fixed_centre {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (x : UnitTorus) :
    Measurable (fun p : Ω ↦ screeningEnergy m hm q U p x) := by
  change Measurable ((fun p : Ω × UnitTorus ↦ screeningEnergy m hm q U p.1 p.2) ∘
    (fun p : Ω ↦ (p,x)))
  exact (measurable_screeningEnergy m hm q U).comp (measurable_prodMk_right (y := x))

theorem measurableSet_physicalActivationScoreEvent (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection ℝ) (x : UnitTorus) :
    MeasurableSet (physicalActivationScoreEvent m hm q U x) :=
  measurableSet_lt (measurable_screeningEnergy_at_fixed_centre m hm q U x) measurable_const

set_option maxHeartbeats 850000 in
theorem measurable_localStageRareCount
    (s : ScreeningLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection ℝ) (z : UnitTorus) (M : ℝ) :
    Measurable (localStageRareCount s m hm U z M) := by
  unfold localStageRareCount
  apply Finset.measurable_sum
  intro i _
  split
  · exact measurable_const
  · exact (show Measurable (fun _ : ℝ ↦ (1 : ℝ)) from measurable_const).indicator
      (measurableSet_physicalActivationScoreEvent m hm s.radius U (s.centre i))

theorem localStageRareCount_le_count
    (s : ScreeningLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection ℝ) (z : UnitTorus) (M t : ℝ) :
    localStageRareCount s m hm U z M t ≤ s.count := by
  calc
    _ ≤ ∑ _ : Fin s.count, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact zero_le_one
      · by_cases ht : t ∈ physicalActivationScoreEvent m hm s.radius U (s.centre i)
        · rw [indicator_of_mem ht]
        · rw [indicator_of_not_mem ht]
          exact zero_le_one
    _ = _ := by simp

theorem measurable_historyRelativeRareCount (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (z : UnitTorus) (M : ℝ) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection ℝ) (b : ScreeningLocationHistory ss) :
    Measurable (fun t ↦ historyRelativeRareCount A L m hm K z M t ss U b) := by
  induction ss generalizing U with
  | nil => exact measurable_const
  | cons s ss ih =>
      exact ((measurable_localStageRareCount s m hm U z M).const_mul _).add
        (ih (U.advanceFixedPattern m hm s b.1) b.2)

theorem historyRelativeRareCount_bounds (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (z : UnitTorus) (M t : ℝ) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection ℝ) (b : ScreeningLocationHistory ss) :
    0 ≤ historyRelativeRareCount A L m hm K z M t ss U b ∧
      historyRelativeRareCount A L m hm K z M t ss U b ≤
        (ss.map fun s ↦ localStageScoreFactor s.radius K A L*(s.count : ℝ)).sum := by
  induction ss generalizing U with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons s ss ih =>
      have h := ih (U.advanceFixedPattern m hm s b.1) b.2
      have hC : 0 ≤ localStageScoreFactor s.radius K A L := by
        unfold localStageScoreFactor
        positivity
      exact ⟨add_nonneg (mul_nonneg hC (localStageRareCount_nonneg s m hm U z M t)) h.1,
        add_le_add (mul_le_mul_of_nonneg_left (localStageRareCount_le_count s m hm U z M t) hC) h.2⟩

def historyGeometricRareCount (m : ℝ) (hm : 0 < m) (z : UnitTorus) (M t r : ℝ) :
    (ss : List ScreeningLocationStage) → ScreeningPotentialSection ℝ → ScreeningLocationHistory ss → ℝ
  | [],_,_ => 0
  | s::ss,U,b => (s.radius.radius/r)^2*localStageRareCount s m hm U z M t +
      historyGeometricRareCount m hm z M t r ss (U.advanceFixedPattern m hm s b.1) b.2

theorem historyRelativeRareCount_le_geometric (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (z : UnitTorus) (M t r C : ℝ) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection ℝ) (b : ScreeningLocationHistory ss)
    (hC : ∀ s ∈ ss, localStageScoreFactor s.radius K A L ≤ C*(s.radius.radius/r)^2) :
    historyRelativeRareCount A L m hm K z M t ss U b ≤ C*historyGeometricRareCount m hm z M t r ss U b := by
  induction ss generalizing U with
  | nil => simp [historyRelativeRareCount,historyGeometricRareCount]
  | cons s ss ih =>
      have h := ih (U.advanceFixedPattern m hm s b.1) b.2 (fun q hq ↦ hC q (List.mem_cons_of_mem _ hq))
      have hs := mul_le_mul_of_nonneg_right (hC s (List.mem_cons_self ..))
        (localStageRareCount_nonneg s m hm U z M t)
      simp only [historyRelativeRareCount,historyGeometricRareCount,mul_add,← mul_assoc]
      exact add_le_add hs h

theorem physicalActivationScoreConstant_eq_radiusRatio
    (q : ScreeningRadius) {g r : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (hδ : 0 < q.delta)
    : (physicalActivationScoreConstant q (Real.toNNReal (g/r^2)) : ℝ) =
      (g/q.delta)*(q.radius/r)^2 := by
  simp only [physicalActivationScoreConstant,NNReal.coe_div,NNReal.coe_mul,
    Real.coe_toNNReal _ hδ.le,Real.coe_toNNReal _ (div_nonneg hg (sq_nonneg _)),NNReal.coe_mk]
  field_simp [hr.ne',hδ.ne']
  ring

theorem localStageScoreFactor_eq_radiusRatio
    (q : ScreeningRadius) {g r : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (hδ : 0 < q.delta)
    (A L : ℝ) :
    localStageScoreFactor q (Real.toNNReal (g/r^2)) A L =
      (g/q.delta*(8*(A*L)^2))*(q.radius/r)^2 := by
  unfold localStageScoreFactor
  rw [physicalActivationScoreConstant_eq_radiusRatio q hg hr hδ]
  ring

theorem physicalActivationScore_error_le_of_radius_le
    (q : ScreeningRadius) {g r δ : ℝ} (hg : 0 ≤ g) (hr : 0 < r) (hδ : 0 < δ)
    (hqδ : δ ≤ q.delta) (hq : q.radius ≤ r) (A L : ℝ) :
    (physicalActivationScoreConstant q (Real.toNNReal (g/r^2)) : ℝ)*
        (32*Real.exp 2*Real.exp (-(A*L))) ≤
      g/δ*(32*Real.exp 2*Real.exp (-(A*L))) := by
  rw [physicalActivationScoreConstant_eq_radiusRatio q hg hr (hδ.trans_le hqδ)]
  have hRatio : q.radius/r ≤ 1 := (div_le_one hr).mpr hq
  have hRatio₀ : 0 ≤ q.radius/r := div_nonneg q.radius_pos.le hr.le
  have hSq : (q.radius/r)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hRatio₀ hRatio 2
  have hG := (mul_le_of_le_one_right (div_nonneg hg (hδ.le.trans hqδ)) hSq).trans
    (div_le_div_of_nonneg_left hg hδ hqδ)
  exact mul_le_mul_of_nonneg_right hG (by positivity)

end PhysicalCoupledLocationStage
end FixedMass
