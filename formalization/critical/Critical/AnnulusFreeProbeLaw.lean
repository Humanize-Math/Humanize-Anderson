import Critical.AnnulusFreeCompleted
import Critical.AnnulusFreeRaw
import Critical.AnnulusFreeBill
import Critical.AnnulusTube
import Critical.AnnulusScalarLaw

/-! The cell noise is the jointly sampled canonical Wiener coordinate.
Locality concerns its version in the completed local observation field. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance whirlTubeLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

open Shield.Alarm.OffBall Cylindrical Cylindrical.Local Cylindrical.Channel
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n k : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "γ" => gaussianReal 0 1

def normalPrice := cost (γ) id

theorem scalar_law (f : Directions n) (hf : ‖f‖ = 1) :
    MeasurePreserving (scalarSample W f) (ν₀) (γ) := by
  refine ⟨(scalarSample_measurable W (F:=fun _ : ℝ => f) stronglyMeasurable_const).comp
    (f:=fun z : ℕ → Ω => ((0:ℝ),z)) (measurable_const.prodMk measurable_id),?_⟩
  rw [Measure.map_congr (scalarSample_ae W _),(joint W n).law,hf]
  norm_num

theorem scalar_zero (f : Directions n) : (∫ z, scalarSample W f z ∂ν₀) = 0 := by
  let d := joint W n
  have h (u : Directions n) :
      (∫ z, d.read u z ∂ν₀) = ∫ z, z ∂gaussianReal 0 (‖u‖^2).toNNReal := by
    rw [← d.law]
    exact (integral_map (f:=id) (d.measurable u).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  have hh : (∫ z, d.read ((-1:ℝ) • f) z ∂ν₀) = (∫ z, d.read f z ∂ν₀) := by
    rw [h,h,neg_one_smul,norm_neg]
  rw [integral_congr_ae (d.scalar (-1) f),integral_const_mul] at hh
  rw [integral_congr_ae (scalarSample_ae W f)]
  change (∫ z, d.read f z ∂ν₀) = 0
  linarith

theorem scalar_inside (f : Directions n) {U : Set UnitTorus}
    (hu : ∀ i, Supported (f i) U) :
    Measurable[(regions W).completed.info U] (scalarSample W f) := by
  refine (regions W).version ?_ (scalarSample_ae W f)
  change Measurable[(rawInfo W U).space]
    (fun z : ℕ → Ω => ∑ i : Fin n, W.evaluate (f i) (z i))
  exact Finset.measurable_sum _ fun i _ => raw_test_measurable W i.val (hu i)

theorem scalar_cell (k : ℕ) {w r : ℝ} (x : UnitTorus) (hr : r/2 ≤ w) :
    Measurable[(regions W).completed.info (closedBall x w)]
      (scalarSample W (Local.test k x r)) := by
  apply scalar_inside
  intro i
  rw [Local.test,oneSlot_apply]
  split
  · exact cell_support _ _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hr))
  filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 from Lp.coeFn_zero ℝ 2 _] with z hz
  exact fun _ => hz

theorem scalar_row [NeZero n] (k : ℕ) {w B : ℝ} (x : UnitTorus)
    (hw : (n:ℝ)⁻¹/2 ≤ w) (hb : normalPrice ≤ B) :
    Row (regions W).completed x w B
      (fun i : Cell n => scalarSample W (Local.test k (tile x i) (n:ℝ)⁻¹)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hu (i : Cell n) := scalar_law W _ (test_one k (tile x i) (inv_pos.mpr hn))
  have hg : MemLp (id : ℝ → ℝ) 128 (γ) := by
    convert standard_moments 128 using 1
  refine ⟨(show 0 ≤ normalPrice from ENNReal.toReal_nonneg).trans hb,
    ⟨fun i => (hu i).measurable,fun _ => scalar_zero _ _,?_,?_⟩,
    fun i => scalar_cell W k _ hw⟩
  · intro i
    exact hg.comp_measurePreserving (hu i)
  intro i
  have he := eLpNorm_comp_measurePreserving (p:=128) hg.aestronglyMeasurable (hu i)
  apply le_trans _ hb
  exact (congrArg ENNReal.toReal he).le

end Critical.Tangent.FreeSum
