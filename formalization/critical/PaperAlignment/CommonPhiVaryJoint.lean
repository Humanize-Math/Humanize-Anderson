import PaperAlignment.CommonPhiVaryTest
import PaperAlignment.CommonPhiRefChart

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix RollingNoise.Six
open scoped ContinuousMap
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j ≤ a.grid.k)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {H : ℕ → KineticMatrix} {hH : ∀ i, matrixCube (H i) (1/8)} (hm : Approaching H Gₐ)
    (g : ∀ i, PhiPlane a (hH i) w) (t : a.grid.arc j)

include hm in
theorem moving_joint (hσ : 0 < σ) (f : UnitTorusL2) :
    Tendsto (fun i => ((g i).faceValue hj t).average (Seed.product P) σ f) atTop
      (𝓝 ((h.faceValue hj t).average (Seed.product P) σ f)) := by
  let b := fun i => (g i).faceValue hj t
  let p := h.faceValue hj t
  have hr (z : ℕ → Ω) : Tendsto (fun i => (b i).resolved z) atTop (𝓝 (p.resolved z)) := by
    obtain ⟨e,he,he'⟩ := hm
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => (g i).ref_resolved hj h t (he' i).1 (he' i).2 z) ?_)
    simpa only [mul_zero] using he.const_mul (refScale a j t.val)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (.of_forall fun i => ((b i).integrable f (Seed.product P) hσ).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · exact .of_forall fun i => .of_forall fun z => (H_bounds _ (Scalar.upper f (b i).model z hσ)).2.1
  refine .of_forall fun z => ?_
  have hc : Chord (fun _ => 1) (fun i => (b i).resolved z) (fun i => (b i).resolved z)
      (p.resolved z) 0 :=
    ⟨.of_forall fun _ => one_ne_zero,hr z,hr z,
      by simp only [sub_self,smul_zero]; exact tendsto_const_nhds⟩
  have hu := (Exposure.moving_outer (hH:=hH) hm p z hσ hc).fst
  have hv := (Scalar.test_smooth f (p.ok hσ f z)).continuousAt.tendsto.comp hu
  rw [p.applies hσ f z]
  exact hv.congr fun i => ((b i).applies hσ f z).symm

end PhiPlane
end Critical.Shield.Prescribed
