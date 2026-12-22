import PaperAlignment.CommonPhiRefChart

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefAmplitudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix
open scoped ContinuousMap
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {X : ℝ} (p : a.Account X) {j : ℕ} (hj : j ≤ a.grid.k)
local notation "𝓘" => Subtype (a.grid.arc j)
local notation "𝓧" => Charts a

def amplitude (d : 𝓧) (t : 𝓘) : ℝ := (plane d).capValue hj t

private theorem origin : matrixCube (G (0,0,0)) (1/8) :=
  Trajectory.Body.cube (0,0,0) (by change ‖(0:MatrixData)‖ ≤ _; norm_num)

private theorem constant_frequency {G : KineticMatrix} (h : matrixCube G (1/8)) :
    (matrixHeat G h).ω 0 = 1 := by
  simp [matrixHeat,matrixSymbol,matrixForm,periodicFrequency,gridPoint]

/-- At the zero mode both free factors are independent of the reference.
The middle expectation retains the full matrix dependence. -/
theorem amplitude_zero (d : 𝓧) (t : 𝓘) :
    amplitude hj d t = time (-t.val) *
      (PhiPlane.normalizer origin (-t.val) 0 0 • Gauge.Shot.channel 0 0
        ((plane d).faceMean hj t - (matrixHeat _ origin).shortGreen (-t.val))).re := by
  simp only [amplitude,PhiPlane.capValue,PhiPlane.normalizer,constant_frequency,
    Gauge.Shot.channel_apply,ContinuousLinearMap.sub_apply,shortGreen_mode]

include p in
theorem amplitude_joint :
    Continuous (fun z : 𝓧 × 𝓘 => amplitude hj z.1 z.2) := by
  simp_rw [amplitude_zero]
  have ht : Continuous (fun u : 𝓧 × 𝓘 => -u.2.val) :=
    (continuous_subtype_val.comp continuous_snd).neg
  have hG := (FixedTrack.short_cont (matrixHeat _ origin)).comp ht
  have hh := (Gauge.Shot.channel 0 0).continuous.comp
    ((moving_mean p hj).sub hG)
  have hc := (PhiPlane.normalizer_continuous origin 0 0).comp ht
  exact (FixedTrack.time_cont.comp ht).mul (Complex.continuous_re.comp (hc.smul hh))

end MovingCap
end Critical.Shield.Prescribed
