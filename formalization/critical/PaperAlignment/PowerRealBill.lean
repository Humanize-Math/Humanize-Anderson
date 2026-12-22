import PaperAlignment.PowerRealLinear
import Critical.AnnulusFreeLocal
import Critical.AnnulusFreeProbeLaw

noncomputable section
namespace Critical.Tangent.FreeSum.RealOrder
open MeasureTheory ProbabilityTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance billFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000
variable {q : ℝ}

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F G : Ω → ℝ} {a b : ℝ}

structure Bill (q : ℝ) (μ : Measure Ω) (F : Ω → ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  meas : Measurable F
  bound : eLpNorm F (order q) μ ≤ ENNReal.ofReal a

theorem Bill.mono (h : Bill q μ F a) (ha : a ≤ b) : Bill q μ F b :=
  ⟨h.nn.trans ha,h.meas,h.bound.trans (ENNReal.ofReal_le_ofReal ha)⟩

theorem Bill.scale (h : Bill q μ F a) (c : ℝ) : Bill q μ (fun z => c * F z) (|c| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn,measurable_const.mul h.meas,?_⟩
  change eLpNorm (c • F) (order q) μ ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_left' h.bound _

theorem Bill.add (h : Bill q μ F a) (k : Bill q μ G b) :
    Bill q μ (fun z => F z + G z) (a+b) := by
  refine ⟨add_nonneg h.nn k.nn,h.meas.add k.meas,?_⟩
  rw [ENNReal.ofReal_add h.nn k.nn]
  exact (eLpNorm_add_le h.meas.aestronglyMeasurable k.meas.aestronglyMeasurable
    (order_ge q)).trans (add_le_add h.bound k.bound)

theorem Bill.sub (h : Bill q μ F a) (k : Bill q μ G b) :
    Bill q μ (fun z => F z - G z) (a+b) := by
  refine ⟨add_nonneg h.nn k.nn,h.meas.sub k.meas,?_⟩
  rw [ENNReal.ofReal_add h.nn k.nn]
  exact (eLpNorm_sub_le h.meas.aestronglyMeasurable k.meas.aestronglyMeasurable
    (order_ge q)).trans (add_le_add h.bound k.bound)

theorem Bill.sum [Fintype α] {Y : α → Ω → ℝ} {b : α → ℝ}
    (h : ∀ i, Bill q μ (Y i) (b i)) :
    Bill q μ (fun z => ∑ i, Y i z) (∑ i, b i) := by
  refine ⟨Finset.sum_nonneg fun i _ => (h i).nn,
    Finset.measurable_sum _ fun i _ => (h i).meas,?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (h i).nn]
  simp_rw [← Finset.sum_apply]
  exact (eLpNorm_sum_le (fun i _ => (h i).meas.aestronglyMeasurable)
    (order_ge q)).trans (Finset.sum_le_sum fun i _ => (h i).bound)

section Row
variable {n L b₀ : ℕ} [NeZero n] {B C T D w : ℝ} {Y H : Cell n → Ω → ℝ}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}

structure Row (q : ℝ) (r : Regions UnitTorus μ) (x : UnitTorus) (w B : ℝ)
    (Y : Cell n → Ω → ℝ) : Prop where
  nn : 0 ≤ B
  centered : Centered q μ Y B
  local_meas : ∀ i, Measurable[r.info (closedBall (tile x i) w)] (Y i)


theorem Row.linear_bill (hY : Row q r x w B Y) (hb : 2*w ≤ (b₀:ℝ)/n)
    (hd : 0 ≤ D) (f : Cell n → ℝ) (hf : (∑ i, f i ^ 2) ≤ D ^ 2) :
    Bill q μ (linear Finset.univ f Y) (colours b₀*(coeff q*B*D)) := by
  have hq := coeff_nn q
  have hc := colours_nn b₀
  have hy := hY.nn
  exact ⟨by positivity,Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hY.centered.measured i),
    mesh_sum r (Nat.pos_of_ne_zero (NeZero.ne _)) hb hY.centered hY.nn hd f x hf hY.local_meas⟩
end Row

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {a b : ℝ}

theorem Bill.indep_product (hx : Bill q μ X a) (hy : Bill q μ Y b) (h : IndepFun X Y μ) :
    Bill q μ (fun z => X z * Y z) (a*b) := by
  have hn := mul_nonneg hx.nn hy.nn
  obtain ⟨hm,he⟩ := independent_mul
    (show MemLp X (order q) μ from ⟨hx.meas.aestronglyMeasurable,
      hx.bound.trans_lt ENNReal.ofReal_lt_top⟩)
    (show MemLp Y (order q) μ from ⟨hy.meas.aestronglyMeasurable,
      hy.bound.trans_lt ENNReal.ofReal_lt_top⟩) h
  refine ⟨hn,hx.meas.mul hy.meas,(ENNReal.le_ofReal_iff_toReal_le hm.2.ne hn).mpr ?_⟩
  apply he.le.trans
  have ex : cost q μ X ≤ a := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx.bound).trans
    (ENNReal.toReal_ofReal hx.nn).le
  have ey : cost q μ Y ≤ b := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hy.bound).trans
    (ENNReal.toReal_ofReal hy.nn).le
  exact mul_le_mul ex ey ENNReal.toReal_nonneg hx.nn

variable {n L b₀ : ℕ} [NeZero n] {B w : ℝ} {Z : Cell n → Ω → ℝ}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}

theorem Row.shell_bill (hZ : Row q r x w B Z) (hm : 4*L ≤ n) (hl : 0 < L)
    (hb : 2*w ≤ (b₀:ℝ)/n) (i : Cell n) :
    Bill q μ (shell hm Z i) (colours b₀*(coeff q*B*(size L)⁻¹)) := by
  exact hZ.linear_bill hb (inv_nonneg.mpr (size_pos hl).le) _ (by
    simp_rw [p_square hm]
    rw [← Finset.mul_sum,p_row hm hl, mul_one,inv_pow])

omit [IsProbabilityMeasure μ] in
theorem Row.indep_shell (hZ : Row q r x w B Z) (hm : 4*L ≤ n) (hw : 0 < w)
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

open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
open Shield.Alarm.OffBall Cylindrical Cylindrical.Local Cylindrical.Channel
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n k : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "γ" => gaussianReal 0 1

def normalPrice (q : ℝ) := cost q (γ) id

theorem scalar_row [NeZero n] (k : ℕ) {w B : ℝ} (x : UnitTorus)
    (hw : (n:ℝ)⁻¹/2 ≤ w) (hb : (normalPrice q) ≤ B) :
    Row q (regions W).completed x w B
      (fun i : Cell n => scalarSample W (Local.test k (tile x i) (n:ℝ)⁻¹)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hu (i : Cell n) := scalar_law W _ (test_one k (tile x i) (inv_pos.mpr hn))
  have hg : MemLp (id : ℝ → ℝ) (order q) (γ) := by
    have hh : order q ≤ (⌈power q⌉₊:ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (Nat.le_ceil (power q))
    exact (standard_moments ⌈power q⌉₊).mono_exponent hh
  refine ⟨(show 0 ≤ (normalPrice q) from ENNReal.toReal_nonneg).trans hb,
    ⟨fun i => (hu i).measurable,fun _ => scalar_zero _ _,?_,?_⟩,
    fun i => scalar_cell W k _ hw⟩
  · intro i
    exact hg.comp_measurePreserving (hu i)
  intro i
  have he := eLpNorm_comp_measurePreserving (p:=(order q)) hg.aestronglyMeasurable (hu i)
  apply le_trans _ hb
  exact (congrArg ENNReal.toReal he).le

end Critical.Tangent.FreeSum.RealOrder



