import Critical.AnnulusFreeReady
import Critical.AnnulusFreeScaleLaw

/-! Local 128th moment of a signed annulus.  The stochastic average
uses disjoint information from the inner primitive. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance localAnnulusFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {a b : ℝ}

theorem Bill.indep_product (hx : Bill μ X a) (hy : Bill μ Y b) (h : IndepFun X Y μ) :
    Bill μ (fun z => X z * Y z) (a*b) := by
  have hn := mul_nonneg hx.nn hy.nn
  obtain ⟨hm,he⟩ := independent_mul
    (show MemLp X 128 μ from ⟨hx.meas.aestronglyMeasurable,
      hx.bound.trans_lt ENNReal.ofReal_lt_top⟩)
    (show MemLp Y 128 μ from ⟨hy.meas.aestronglyMeasurable,
      hy.bound.trans_lt ENNReal.ofReal_lt_top⟩) h
  refine ⟨hn,hx.meas.mul hy.meas,(ENNReal.le_ofReal_iff_toReal_le hm.2.ne hn).mpr ?_⟩
  apply he.le.trans
  have ex : cost μ X ≤ a := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx.bound).trans
    (ENNReal.toReal_ofReal hx.nn).le
  have ey : cost μ Y ≤ b := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hy.bound).trans
    (ENNReal.toReal_ofReal hy.nn).le
  exact mul_le_mul ex ey ENNReal.toReal_nonneg hx.nn

variable {n L b₀ : ℕ} [NeZero n] {B w : ℝ} {Z : Cell n → Ω → ℝ}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}

def shell (hm : 4*L ≤ n) (Z : Cell n → Ω → ℝ) (i : Cell n) : Ω → ℝ :=
  linear Finset.univ (p hm i) Z

theorem Row.shell_bill (hZ : Row r x w B Z) (hm : 4*L ≤ n) (hl : 0 < L)
    (hb : 2*w ≤ (b₀:ℝ)/n) (i : Cell n) :
    Bill μ (shell hm Z i) (colours b₀*(16*B*(size L)⁻¹)) := by
  exact hZ.linear_bill hb (inv_nonneg.mpr (size_pos hl).le) _ (by
    simp_rw [p_square hm]
    rw [← Finset.mul_sum,p_row hm hl, mul_one,inv_pow])

omit [IsProbabilityMeasure μ] in
theorem Row.indep_shell (hZ : Row r x w B Z) (hm : 4*L ≤ n) (hw : 0 < w)
    (hs : ∀ (i : Cell n) d, 6*w ≤ dist (tile x i) (tile x i + displacement n (L:=L) d))
    (i : Cell n) (hmx : Measurable[r.info (closedBall (tile x i) w)] X) :
    IndepFun X (shell hm Z i) μ := by
  let V := ⋃ j ∈ neighbors hm i, closedBall (tile x j) w
  have hd : Disjoint (closedBall (tile x i) w) V := by
    simp only [V,Set.disjoint_iUnion_right]
    intro j hj
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hj
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have h := dist_triangle (tile x i) t (tile x (i+offset hm d))
    rw [tile_offset hm] at h ht'
    have h₁ := mem_closedBall.mp ht
    have h₂ := mem_closedBall.mp ht'
    rw [dist_comm] at h₁
    linarith [hs i d]
  have hsum : Measurable[r.info V] (shell hm Z i) := by
    apply Finset.measurable_sum
    intro j _
    by_cases hj : j ∈ neighbors hm i
    · have hsub : closedBall (tile x j) w ⊆ V := fun t ht =>
        Set.mem_iUnion₂.mpr ⟨j,hj,ht⟩
      exact measurable_const.mul ((hZ.local_meas j).mono (r.mono hsub) le_rfl)
    · simp only [p,if_neg hj,zero_mul]
      exact measurable_const
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs' ht'
  exact r.sep hd _ _ (hs'.preimage hmx) (ht'.preimage hsum)

end Critical.Tangent.FreeSum
