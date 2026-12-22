import Critical.AnnulusFreeProbe

/-! A local coefficient times an annular average is centered even
when the coefficient itself is not.  All active cells at distance
at most one sensing width are in the same enlarged ball. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance outerLocalRingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L b₀ : ℕ} [NeZero n] {B A w : ℝ} {Z : Cell n → Ω → ℝ}
    {r : Regions UnitTorus μ} {x : UnitTorus}

omit [NeZero n] in
theorem Row.shell_mean (hZ : Row r x w B Z) (hm : 4*L ≤ n) (i : Cell n) :
    (∫ z, shell hm Z i z ∂μ) = 0 := by
  unfold shell linear
  rw [integral_finset_sum _ (fun j _ =>
    ((hZ.centered.mem j).integrable (by norm_num)).const_mul _)]
  exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul,hZ.centered.mean,mul_zero]

omit [IsProbabilityMeasure μ] in
theorem Row.outer_shell (hZ : Row r x w B Z) (hm : 4*L ≤ n)
    (hu : ∀ (i : Cell n) d,
      dist (tile x i) (tile x i + displacement n (L:=L) d) ≤ 2*(L:ℝ)/n)
    (hs : 6*w ≤ (L:ℝ)/n) (k i : Cell n) (hki : dist (tile x i) (tile x k) ≤ w) :
    Measurable[r.info (closedBall (tile x k) (4*(L:ℝ)/n))] (shell hm Z i) := by
  apply Finset.measurable_sum
  intro j _
  by_cases hj : j ∈ neighbors hm i
  · have hsub : closedBall (tile x j) w ⊆ closedBall (tile x k) (4*(L:ℝ)/n) := by
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hj
      rw [tile_offset hm]
      intro t ht
      apply mem_closedBall.mpr
      have hh := dist_triangle t (tile x i + displacement n d) (tile x i)
      rw [dist_comm (tile x i + displacement n d) (tile x i)] at hh
      have hd := dist_triangle t (tile x i) (tile x k)
      have hn : (0:ℝ) ≤ L/n := by positivity
      have hu' := hu i d
      rw [mul_div_assoc] at hu' ⊢
      linarith only [hki,hs,hh,hd,hn,hu',mem_closedBall.mp ht]
    exact measurable_const.mul ((hZ.local_meas j).mono (r.mono hsub) le_rfl)
  · simp only [p,if_neg hj,zero_mul]
    exact measurable_const

theorem Row.cross_mean (hZ : Row r x w B Z) (hm : 4*L ≤ n) (hl : 0 < L)
    (hw : 0 < w) (hb : 2*w ≤ (b₀:ℝ)/n)
    (hs : ∀ (i : Cell n) d, 6*w ≤ dist (tile x i) (tile x i + displacement n (L:=L) d))
    {i : Cell n} {Y : Ω → ℝ} (hy : Bill μ Y A)
    (hmx : Measurable[r.info (closedBall (tile x i) w)] Y) :
    (∫ z, Y z * shell hm Z i z ∂μ) = 0 := by
  rw [(hZ.indep_shell hm hw hs i hmx).integral_mul' hy.meas.aestronglyMeasurable
    (hZ.shell_bill hm hl hb i).meas.aestronglyMeasurable,hZ.shell_mean,mul_zero]

structure Actions (r : Regions UnitTorus μ) (x : UnitTorus) (w B : ℝ)
    (I : Cell n → Finset (Cell n)) (Y : Cell n → Cell n → Ω → ℝ) : Prop where
  nn : 0 ≤ B
  measured : ∀ k, ∀ i ∈ I k, Bill μ (Y k i) B
  inside : ∀ k, ∀ i ∈ I k, Measurable[r.info (closedBall (tile x i) w)] (Y k i)

def innerSum (hm : 4*L ≤ n) (I : Cell n → Finset (Cell n))
    (Y : Cell n → Cell n → Ω → ℝ) (Z : Cell n → Ω → ℝ) (k : Cell n) (z : Ω) :=
  ∑ i ∈ I k, Y k i z * shell hm Z i z

variable {I : Cell n → Finset (Cell n)} {Y : Cell n → Cell n → Ω → ℝ}

theorem Actions.rows (hY : Actions r x w A I Y) (hZ : Row r x w B Z)
    (hm : 4*L ≤ n) (hl : 0 < L) (hw : 0 < w) (hb : 2*w ≤ (b₀:ℝ)/n)
    (hd : 6*w ≤ (L:ℝ)/n)
    (hs : ∀ (i : Cell n) d, 6*w ≤ dist (tile x i) (tile x i + displacement n (L:=L) d))
    (hu : ∀ (i : Cell n) d, dist (tile x i) (tile x i + displacement n (L:=L) d) ≤ 2*(L:ℝ)/n)
    (hi : ∀ k, ∀ i ∈ I k, dist (tile x i) (tile x k) ≤ w)
    {Q : ℝ} (hq : ∀ k, ((I k).card:ℝ) ≤ Q) :
    Row r x (4*(L:ℝ)/n) (Q*(A*(colours b₀*(16*B*(size L)⁻¹)))) (innerSum hm I Y Z) := by
  let c := A*(colours b₀*(16*B*(size L)⁻¹))
  have hc : 0 ≤ c := mul_nonneg hY.nn (hZ.shell_bill hm hl hb 0).nn
  have he (k i : Cell n) (h : i ∈ I k) : Bill μ (fun z => Y k i z * shell hm Z i z) c :=
    (hY.measured k i h).indep_product (hZ.shell_bill hm hl hb i)
      (hZ.indep_shell hm hw hs i (hY.inside k i h))
  have hf (k : Cell n) : Bill μ (innerSum hm I Y Z k) (Q*c) := by
    have hh := Bill.sum (fun i : I k => he k i i.property)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hh
    unfold innerSum
    simp_rw [← Finset.sum_attach (I k)]
    exact hh.mono (mul_le_mul_of_nonneg_right (hq k) hc)
  refine ⟨(hf 0).nn,⟨fun i => (hf i).meas,?_,?_,?_⟩,?_⟩
  · intro k
    unfold innerSum
    rw [integral_finset_sum _ (fun i h =>
      (show MemLp (fun z => Y k i z * shell hm Z i z) 128 μ from
        ⟨(he k i h).meas.aestronglyMeasurable,(he k i h).bound.trans_lt ENNReal.ofReal_lt_top⟩).integrable
          (by norm_num))]
    exact Finset.sum_eq_zero fun i h => hZ.cross_mean hm hl hw hb hs (hY.measured k i h)
      (hY.inside k i h)
  · exact fun i => ⟨(hf i).meas.aestronglyMeasurable,
      (hf i).bound.trans_lt ENNReal.ofReal_lt_top⟩
  · intro i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hf i).bound).trans_eq
      (ENNReal.toReal_ofReal (hf i).nn)
  intro k
  apply Finset.measurable_sum
  intro i h
  have hsub : closedBall (tile x i) w ⊆ closedBall (tile x k) (4*(L:ℝ)/n) := by
    intro t ht
    apply mem_closedBall.mpr
    rw [mul_div_assoc]
    have hn : (0:ℝ) ≤ L/n := by positivity
    linarith only [dist_triangle t (tile x i) (tile x k),mem_closedBall.mp ht,hi k i h,hd,hn]
  exact ((hY.inside k i h).mono (r.mono hsub) le_rfl).mul
    (hZ.outer_shell hm hu hd k i (hi k i h))

end Critical.Tangent.FreeSum
