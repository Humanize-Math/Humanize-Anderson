import Critical.JointOffModulus
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! A polynomial anchored grid controls the complete weighted
rough-kernel event. Both the centers and the cardinality bound are
independent of the random medium. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000

variable {A b D L w t z₀ z₁ f a : ℝ} {Z : Type} [MeasurableSpace Z]

structure Net (o : UnitTorus) (w L z B C : ℝ) where
  I : Type
  finite : Fintype I
  x : I → UnitTorus
  y : I → UnitTorus
  count : ((@Fintype.card I finite) : ℝ) ≤ C*L^32
  near : ∀ i, dist (x i) (y i)/w ≤ (B+2)*(1+|Real.log z|)
  anchor : ∀ i, dist (x i) o ≤ 3*w

theorem threshold (hf : 0 < f) (hl : 1 ≤ L) : 0 < roughThreshold f L 4 := by
  have hh := Real.log_nonneg hl
  have hl' : 0 < L := zero_lt_one.trans_le hl
  unfold roughThreshold
  positivity

theorem rough_grid (hA : 0 ≤ A) (hb : 0 < b) (hd : 0 ≤ D) (hf : 0 < f) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ᶠ L in atTop,
    ∀ {w z : ℝ}, 0 < w → w ≤ 1 → roughThreshold f L 4 ≤ z → z ≤ 1 →
    ∀ o : UnitTorus, ∃ d : Net o w L z B C, ∀ {t : ℝ} (ht : 0 < t)
      (V : UnitTorusOperator), KernelCost ht w A b V → Smooth ht w D V →
      (∀ i, physicalRoughKernelEnvelope ht w V (d.x i) (d.y i) ≤ 3*z/4) →
      ∀ u ∈ Metric.closedBall o (2*w), ∀ v, physicalRoughKernelEnvelope ht w V u v ≤ z := by
  obtain ⟨B,hB,hfar⟩ := exists_polynomial_exponential_separation_cutoff hA hb 16
  obtain ⟨C,hC,hCard⟩ := eventually_physicalSmallThreshold_grid_card_le hB.le hf
  have h₀ : 0 ≤ D+16*A := by positivity
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [hCard,eventually_ge_atTop (1:ℝ),
    eventually_physicalSmallThreshold_grid_spacing hB.le h₀ hf] with L hcount hl hspace
  intro w z hw hu hz hz₁ o
  have hz' := (threshold hf hl).trans_le hz
  obtain ⟨I,inst,x,y,hN,hDist,hAnchor,hCover⟩ :=
    exists_physicalSmallThreshold_grid_nearPairs_anchored (z := z) hw hu hl hB.le o
  refine ⟨⟨I,inst,x,y,hN.trans (hcount (by decide) hz hz₁),hDist,hAnchor⟩,?_⟩
  intro t ht V hk hs he u hu' v
  by_cases h : B*(1+|Real.log z|) ≤ dist u v/w
  · have hh := hfar hz' hz₁ h
    refine le_trans ?_ (hh.trans (half_le_self hz'.le))
    have hm := mul_le_mul_of_nonneg_left (hk u v) (by positivity : 0 ≤ (1+dist u v/w)^16)
    unfold physicalRoughKernelEnvelope
    exact (le_of_eq (by ring)).trans (hm.trans_eq (by unfold edge; ring))
  obtain ⟨i,hx,hy⟩ := hCover u hu' v (le_of_not_ge h)
  have hl₀ := zero_lt_one.trans_le hl
  have hr : w/L^3 ≤ w := div_le_self hw.le (one_le_pow₀ hl)
  have hclose : dist u (x i)/w+dist v (y i)/w ≤ 2/L^3 := by
    refine (add_le_add (div_le_div_of_nonneg_right hx hw.le)
      (div_le_div_of_nonneg_right hy hw.le)).trans_eq ?_
    field_simp
    ring
  have hbound := (hk (x i) (y i)).trans (mul_le_of_le_one_right hA (edge_le_one hb hw _ _))
  have hdiff := (hs u v (x i) (y i) (hx.trans hr) (hy.trans hr)).trans
    (mul_le_mul_of_nonneg_left hclose hd)
  refine (physicalRoughKernelEnvelope_le_nearby ht hw (by positivity) (by positivity)
    hA hd V u v (x i) (y i) (le_of_not_ge h) hclose hbound hdiff).trans ?_
  exact (add_le_add (he i) (hspace (by decide) hz hz₁)).trans_eq (by ring)

def SmallPoints (μ : Measure Z) (V : Z → UnitTorusOperator) (ht : 0 < t)
    (w L z₀ z₁ B a : ℝ) : Prop :=
  ∀ z ∈ Icc z₀ z₁, ∀ x y, dist x y/w ≤ B*(1+|Real.log z|) →
    μ.real {u | 3*z/4 < physicalRoughKernelEnvelope ht w (V u) x y} ≤ Real.exp (-(a*L*z^2))

theorem point_to_window (hA : 0 ≤ A) (hb : 0 < b) (hd : 0 ≤ D) (hf : 0 < f)
    (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L in atTop, ∀ {w t z₁ : ℝ}, 0 < w → w ≤ 1 →
    ∀ (ht : 0 < t), z₁ ≤ 1 → ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
      {V : Z → UnitTorusOperator}, (∀ u, KernelCost ht w A b (V u)) → (∀ u, Smooth ht w D (V u)) →
      SmallPoints μ V ht w L (roughThreshold f L 4) z₁ B a →
      RoughWindow μ V ht w L (roughThreshold f L 4) z₁ (a/2) 1 := by
  obtain ⟨B,C,hB,hC,h⟩ := rough_grid hA hb hd hf
  have hq := half_lt_self ha
  refine ⟨B+2,by positivity,?_⟩
  filter_upwards [h,eventually_physicalSmallThreshold_net_error_lt_rough hf (half_pos ha)
    hq hq hC 32] with L hg hn
  intro w t z₁ hw hu ht hz₁ Z _ μ _ V hk hs hp o z hz
  obtain ⟨d,hd⟩ := hg hw hu hz.1 (hz.2.trans hz₁) o
  letI : Fintype d.I := d.finite
  let E (i : d.I) := {u | 3*z/4 < physicalRoughKernelEnvelope ht w (V u) (d.x i) (d.y i)}
  have he : (physicalRoughKernelGood ht w z V o)ᶜ ⊆ ⋃ i, E i := by
    intro u hu
    by_contra he
    apply hu
    exact hd ht (V u) (hk u) (hs u) (fun i => le_of_not_gt fun hi => he (mem_iUnion.mpr ⟨i,hi⟩))
  have hi (i : d.I) := hp z hz (d.x i) (d.y i) (d.near i)
  have hh := hn (by decide) hz.1 d.count
  rw [← ofReal_measureReal (μ := μ) (s := (physicalRoughKernelGood ht w z V o)ᶜ)
    (measure_ne_top _ _),one_mul]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono he).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => Real.exp (-(a*L*z^2))) (fun i _ => hi i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _))
    (Nat.cast_nonneg _)).trans hh.le

end Critical.Shield.Alarm.OffBall.Source
