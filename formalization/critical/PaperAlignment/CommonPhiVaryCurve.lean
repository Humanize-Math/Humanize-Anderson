import PaperAlignment.CommonPhiVarySlice
import PaperAlignment.CommonPhiVaryGlue
import PaperAlignment.CommonClosedStripVariation

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryCurveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent Alarm
open scoped ContDiff
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {C θ : ℝ} {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

open Trajectory
open scoped ENNReal
local notation "Slice" => ℝ × State
variable {X : ℝ} (p : a.Account X)

theorem slice_ray {z v : Args} {V : ℝ} {f : UnitTorusL2}
    (h : Secant.Direction (monitor hj hs σ f) z v V) (hv : v.2 = 0) :
    Ray (slice hj hs z.2 σ f) z.1 v.1 V := by
  intro r hr
  have ht : Tendsto (fun u : ℝ => (z,u)) (𝓝[>] 0) (𝓝 (z,(0:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [ht.eventually h,self_mem_nhdsWithin] with u hu hp
  have hh : 0 < u := hp
  change |monitor hj hs σ f (z+u • v) - monitor hj hs σ f z| ≤ V * |u| at hu
  have he : z+u • v = (z.1+u • v.1,z.2) := by
    ext1
    · rfl
    change z.2 + u • v.2 = z.2
    rw [hv,smul_zero,add_zero]
  rw [he,abs_of_pos hh] at hu
  rw [Real.dist_eq]
  exact hu.trans (mul_le_mul_of_nonneg_right hr.le hh.le)

include p in
theorem variation_on_slice {r : MatrixData} {u w : ℝ} {D : Finset UnitTorusL2} {f : UnitTorusL2}
    {γ : ℝ → Slice} {g : Args → Args} (hσ : 0 < σ) (hf : f ∈ D)
    (hb : ∀ t ∈ Icc u w, (γ t,r) ∈ admissible a)
    (ha : ∀ t ∈ Icc u w, g (γ t,r) ∈ Active hj hs σ D n θ C (γ t,r))
    (hv : ∀ t ∈ Icc u w, (g (γ t,r)).2 = 0)
    (hd : ∀ t ∈ Icc u w, HasDerivWithinAt γ (g (γ t,r)).1 (Icc u w) t) :
    eVariationOn (slice hj hs r σ f ∘ γ) (Icc u w) ≤
      ENNReal.ofReal (3*Real.exp (-n/10)*(w-u)) := by
  have hl (t) (ht : t ∈ Icc u w) : NearLip (slice hj hs r σ f) (γ t) :=
    slice_lip hj hs p (hb t ht) hσ f
  apply closed_strip_variation (by positivity)
  · intro _ t ht
    exact (hl t ht).continuousAt.comp_continuousWithinAt (hd t ht).continuousWithinAt
  intro c d hc hd' _
  have hi {t} (ht : t ∈ Icc c d) : t ∈ Ioo u w :=
    ⟨hc.trans_le ht.1,ht.2.trans_lt hd'⟩
  apply Slow.total_variation _ (by positivity)
  refine slow_of_rays (d:=fun t => (g (γ t,r)).1) ?_
    (fun t ht => hl t (Ioo_subset_Icc_self (hi ht))) ?_
  · intro t ht
    exact (hd t (Ioo_subset_Icc_self (hi ht))).hasDerivAt
      (Icc_mem_nhds (hi ht).1 (hi ht).2)
  intro t ht
  have hu := Ioo_subset_Icc_self (hi (Ico_subset_Icc_self ht))
  exact slice_ray hj hs (mem_iInter₂.mp (ha t hu).2 f hf) (hv t hu)

end MovingCap
end Critical.Shield.Prescribed
