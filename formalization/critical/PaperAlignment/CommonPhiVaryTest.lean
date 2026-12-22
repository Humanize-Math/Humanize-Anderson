import PaperAlignment.CommonPhiVaryOuter

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


open RealAxis.HeatSymbol Method.Vary.Lens Method.Vary.Lens.Annular
namespace Exposure
variable {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : PhiPlane.Approaching H Gₐ)
  {Z : Type} [MeasurableSpace Z] {σ : ℝ} (y₀ : Exposure Z hₐ t δ) (z : Z)
  (p l : ∀ n, Exposure Z (hH n) t δ)
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)
local notation "α₀" => matrixHeat Gₐ hₐ

open Lens.Scalar

include hm in
theorem moving_detector (hs : 0 < σ) (f : UnitTorusL2) {v : State} {D : Operator}
    (hp : Chord θ (fun n => principal (p n).bare.ref) (fun n => principal (l n).bare.ref)
      (principal y₀.bare.ref) (Lens.jet v))
    (hc : Chord θ (fun n => (p n).bare.V z) (fun n => (l n).bare.V z) (y₀.bare.V z) D) :
    Chord θ (fun n => (p n).detector σ f z) (fun n => (l n).detector σ f z)
      (y₀.detector σ f z) (fderiv ℝ (reading hₐ t σ f) (y₀.resolved z) (y₀.motion z v D)) := by
  have he := moving_resolve hm y₀ z p l hp hc
  have hq := moving_outer (hH:=hH) hm y₀ z hs he
  have hu := test_smooth f (y₀.ok hs f z)
  have hd := hq.map (hu.hasStrictFDerivAt le_rfl)
  simp_rw [fun n => (p n).applies hs f z,fun n => (l n).applies hs f z,
    y₀.applies hs f z,reading]
  rw [fderiv_comp _ (hu.differentiableAt le_rfl) ((y₀.outer_smooth hs z).differentiableAt le_rfl),
    ContinuousLinearMap.comp_apply]
  exact hd

end Exposure
end Critical.Shield.Prescribed
