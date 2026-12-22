import PaperAlignment.CommonPhiVaryReading
import PaperAlignment.CommonPhiVaryJoint
import PaperAlignment.CommonPhiVaryCost

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "𝓧" => Charts a
variable {X : ℝ} (p : a.Account X)

include p in
theorem moving_continuous (t : a.grid.arc j) (hσ : 0 < σ) (f : UnitTorusL2) :
    Continuous (fun d : 𝓧 => ((plane d).faceValue hj t).average (Seed.product P) σ f) := by
  apply continuous_iff_continuousAt.mpr
  intro d
  apply tendsto_iff_seq_tendsto.mpr
  intro b hb
  let g (i : ℕ) := PhiInputs.plane (frozen d (b i))
  have hg := (plane d).moving_joint hj (approaching hb) g t hσ f
  let k := PhiPlane.price a X (-t.val) σ f
  have hc : Tendsto (fun i => k*dist (PhysicalCap.fromVariance (b i).val.1)
      (PhysicalCap.fromVariance d.val.1)) atTop (𝓝 0) := by
    have hh := (PhysicalCap.fromVariance_continuous.comp continuous_subtype_val.fst).continuousAt.tendsto.comp hb
    simpa only [Function.comp_def,dist_self,mul_zero] using (hh.dist (tendsto_const_nhds (x:=PhysicalCap.fromVariance d.val.1))).const_mul k
  obtain ⟨R,hR,hR',hr⟩ := (plane d).toPosition.scale_window
  have hh := (PhysicalCap.fromVariance_continuous.comp continuous_subtype_val.fst).continuousAt.tendsto.comp hb
  have hu : Tendsto (fun i => ((plane (b i)).faceValue hj t).average (Seed.product P) σ f -
      ((g i).faceValue hj t).average (Seed.product P) σ f) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hc)
    filter_upwards [hh.eventually hr] with i hi
    rw [← dist_eq_norm]
    have hs' : - -t.val ∈ a.grid.arc j := by rw [neg_neg]; exact t.property
    exact (g i).fixed_average hj (plane (b i)) hs' p hR hR' (hr.self_of_nhds (g i).toPosition)
      (hi (plane (b i)).toPosition) hσ f
  simpa only [sub_add_cancel,zero_add,Function.comp_def] using hu.add hg

include p in
theorem monitor_continuous (hσ : 0 < σ) (f : UnitTorusL2) :
    ContinuousOn (monitor hj hs σ f) (admissible a) := by
  rw [continuousOn_iff_continuous_restrict]
  let t : a.grid.arc j := ⟨-s,hs⟩
  apply (moving_continuous hj p t hσ f).congr
  intro d
  change _ = monitor hj hs σ f d.val
  rw [monitor_eq hj hs d.property (plane d) rfl rfl]
  have he {s₁ s₂ : ℝ} (h₁ : -s₁ ∈ a.grid.arc j) (h₂ : -s₂ ∈ a.grid.arc j)
      (e : s₁ = s₂) :
      ((plane d).exposure hj h₁).average (Seed.product P) σ f =
        ((plane d).exposure hj h₂).average (Seed.product P) σ f := by
    subst s₂
    rfl
  exact he (s₁:=- -s) (by rwa [neg_neg]) hs (neg_neg s)

end MovingCap
end Critical.Shield.Prescribed
