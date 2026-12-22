import PaperAlignment.CommonPhiVaryReading
import PaperAlignment.CommonPhiVaryCost
import Critical.StripRay

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVarySliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open PhysicalCap
local notation "Slice" => ℝ × State
variable {X : ℝ} (p : a.Account X)

private theorem active_smooth {z : Slice} (hz : 0 < z.2.2.1) :
    ContDiffAt ℝ 1 fromVariance z := by
  have hi : ContDiffAt ℝ 1 (fun y : Slice => y) z := contDiffAt_id
  have hh := hi.snd.snd.fst.sqrt hz.ne'
  have hc : ContDiffAt ℝ 1 (fun _ : Slice => (0:State)) z := contDiffAt_const
  exact hi.fst.neg.prodMk ((hi.snd.fst.prodMk (hh.prodMk hi.snd.snd.snd)).prodMk hc)

def slice (r : MatrixData) (σ : ℝ) (f : UnitTorusL2) (z : Slice) := monitor hj hs σ f (z,r)

include p in
theorem slice_lip {z : Args} (hz : z ∈ admissible a) (hσ : 0 < σ) (f : UnitTorusL2) :
    Trajectory.NearLip (slice hj hs z.2 σ f) z.1 := by
  let d : Charts a := ⟨z,hz⟩
  let h := plane d
  obtain ⟨R,hR,hR',hr⟩ := h.toPosition.scale_window
  obtain ⟨K,U,hU,hK⟩ := (active_smooth (z:=z.1) hz.1.1).exists_lipschitzOnWith
  let D := PhiPlane.price a X s σ f
  let A := {y : Slice | (y,z.2) ∈ admissible a}
  have ha : A ∈ 𝓝 z.1 := by
    have hc : Continuous (fun y : Slice => (y,z.2)) := continuous_id.prodMk continuous_const
    exact (hc.tendsto z.1).eventually ((admissible_open a).mem_nhds hz)
  let V := {y : Slice | ∀ g : Position a (fromVariance y), RollingNoise.Box.Fits R g.indexScale}
  have hv : V ∈ 𝓝 z.1 := (fromVariance_continuous.tendsto z.1).eventually hr
  refine ⟨(|D|+1)*((K:ℝ)+1),by positivity,A ∩ V ∩ U,
    inter_mem (inter_mem ha hv) hU,?_⟩
  rintro y ⟨⟨hy,hy'⟩,h₁⟩ u ⟨⟨hu,hu'⟩,h₂⟩
  have gy : PhiPlane a (reference_cube d) (fromVariance y) := plane (a:=a) ⟨(y,z.2),hy⟩
  have gu : PhiPlane a (reference_cube d) (fromVariance u) := plane (a:=a) ⟨(u,z.2),hu⟩
  rw [slice,slice,monitor_eq hj hs hy gy rfl rfl,monitor_eq hj hs hu gu rfl rfl]
  refine (gu.fixed_average hj gy hs p hR hR' (hu' gu.toPosition) (hy' gy.toPosition) hσ f).trans ?_
  rw [mul_assoc]
  exact mul_le_mul ((le_abs_self D).trans (lt_add_one _).le)
    ((hK.dist_le_mul _ h₁ _ h₂).trans (mul_le_mul_of_nonneg_right
      (lt_add_one _).le dist_nonneg)) dist_nonneg (by positivity)

end MovingCap
end Critical.Shield.Prescribed
