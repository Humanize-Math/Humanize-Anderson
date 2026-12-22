import Critical.AnnulusFreeCancel

/-! Assembly of the two centered products and their deterministic
mean coefficients at a fixed mesh displacement. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularCostBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F G : Ω → ℝ} {a b : ℝ}

structure Bill (μ : Measure Ω) (F : Ω → ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  meas : Measurable F
  bound : eLpNorm F 128 μ ≤ ENNReal.ofReal a

theorem Bill.mono (h : Bill μ F a) (ha : a ≤ b) : Bill μ F b :=
  ⟨h.nn.trans ha,h.meas,h.bound.trans (ENNReal.ofReal_le_ofReal ha)⟩

theorem Bill.scale (h : Bill μ F a) (c : ℝ) : Bill μ (fun z => c * F z) (|c| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn,measurable_const.mul h.meas,?_⟩
  change eLpNorm (c • F) 128 μ ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_left' h.bound _

theorem Bill.add (h : Bill μ F a) (k : Bill μ G b) :
    Bill μ (fun z => F z + G z) (a+b) := by
  refine ⟨add_nonneg h.nn k.nn,h.meas.add k.meas,?_⟩
  rw [ENNReal.ofReal_add h.nn k.nn]
  exact (eLpNorm_add_le h.meas.aestronglyMeasurable k.meas.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add h.bound k.bound)

theorem Bill.sub (h : Bill μ F a) (k : Bill μ G b) :
    Bill μ (fun z => F z - G z) (a+b) := by
  refine ⟨add_nonneg h.nn k.nn,h.meas.sub k.meas,?_⟩
  rw [ENNReal.ofReal_add h.nn k.nn]
  exact (eLpNorm_sub_le h.meas.aestronglyMeasurable k.meas.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add h.bound k.bound)

theorem Bill.sum [Fintype α] {Y : α → Ω → ℝ} {b : α → ℝ}
    (h : ∀ i, Bill μ (Y i) (b i)) :
    Bill μ (fun z => ∑ i, Y i z) (∑ i, b i) := by
  refine ⟨Finset.sum_nonneg fun i _ => (h i).nn,
    Finset.measurable_sum _ fun i _ => (h i).meas,?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (h i).nn]
  simp_rw [← Finset.sum_apply]
  exact (eLpNorm_sum_le (fun i _ => (h i).meas.aestronglyMeasurable)
    (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (Finset.sum_le_sum fun i _ => (h i).bound)

section Row
variable {n L b₀ : ℕ} [NeZero n] {B C T D w : ℝ} {Y H : Cell n → Ω → ℝ}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}

structure Row (r : Regions UnitTorus μ) (x : UnitTorus) (w B : ℝ)
    (Y : Cell n → Ω → ℝ) : Prop where
  nn : 0 ≤ B
  centered : Centered μ Y B
  local_meas : ∀ i, Measurable[r.info (closedBall (tile x i) w)] (Y i)

omit [NeZero n] [IsProbabilityMeasure μ] in
theorem colours_nn (b : ℕ) : 0 ≤ colours b := sq_nonneg _

omit [NeZero n] [IsProbabilityMeasure μ] in
theorem tileCost_nn : 0 ≤ tileCost := by
  unfold tileCost
  positivity

theorem Row.linear_bill (hY : Row r x w B Y) (hb : 2*w ≤ (b₀:ℝ)/n)
    (hd : 0 ≤ D) (f : Cell n → ℝ) (hf : (∑ i, f i ^ 2) ≤ D ^ 2) :
    Bill μ (linear Finset.univ f Y) (colours b₀*(16*B*D)) := by
  have hc := colours_nn b₀
  have hy := hY.nn
  exact ⟨by positivity,Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hY.centered.measured i),
    r.mesh_sum (Nat.pos_of_ne_zero (NeZero.ne _)) hb hY.centered hY.nn hd f x hf hY.local_meas⟩

def rowCost (b L : ℕ) (B C T D d : ℝ) :=
  |d| * (colours b*(16*B*T)) + colours b*((colours b*(254*B*C*tileCost))*(D/size L))

theorem Row.remainder_bill (hY : Row r x w B Y) (hH : Row r x w C H)
    (hm : 4*L ≤ n) (hl : 0 < L) (hw : 0 < w) (hu : w ≤ 1) (hb : 2*w ≤ (b₀:ℝ)/n)
    (hs : ∀ (i : Cell n) d, 6*w ≤ dist (tile x i) (tile x i + displacement n (L:=L) d))
    (ht : 0 ≤ T) (hd : 0 ≤ D) (f g : Cell n → ℝ)
    (he : (∑ i, (g-f) i ^ 2) ≤ T^2) (hg : (∑ i, g i ^ 2) ≤ D^2) (d : ℝ) :
    Bill μ (remainder hm f g Y H d) (rowCost b₀ L B C T D d) := by
  refine ((hY.linear_bill hb ht _ (conv_square hm hl _ he)).scale d).add ?_
  have hc := colours_nn b₀
  have hy := hY.nn
  have hh := hH.nn
  have hl' := size_pos hl
  have htc := tileCost_nn
  exact ⟨by positivity,measurable_array _ _ _ hY.centered.measured hH.centered.measured,
    r.pair_coeff hm hl hw hu hb hY.centered hH.centered hy hh hd g x
      hY.local_meas hH.local_meas hg hs false⟩

end Row
end Critical.Tangent.FreeSum
