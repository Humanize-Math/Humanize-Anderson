import PaperAlignment.CommonPhiCap

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapValueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The expected zero Fourier mode, in the coordinates r = exp u.
The reciprocal Green symbols act on the two slots separately. -/
def capValue (u : a.grid.arc j) : ℝ :=
  time (-u.val) * (normalizer hₐ (-u.val) 0 0 • Gauge.Shot.channel 0 0
    (h.faceMean hj u - (α₀).shortGreen (-u.val))).re

theorem capValue_eq (u : a.grid.arc j) (r₀ : ℝ) :
    h.capValue hj u = (Real.exp u.val)^2 *
      (Cubic.avg (P₀) ((h.slots hj (s:=-u.val)
        (by rw [neg_neg]; exact u.property) r₀).sample 0 0)).re := by
  let G := (α₀).shortGreen (-u.val)
  let R := (h.faceValue hj u).resolved
  let c := normalizer hₐ (-u.val) 0 0
  let T := Gauge.Shot.channel 0 0
  have he : time (-u.val) = (Real.exp u.val)^2 := by rw [time,neg_neg]
  rw [capValue,he]
  change _ = _ * (∫ z, c • T (R z-G) ∂(P₀)).re
  have hr : Integrable R (P₀) := h.face_integrable hj u
  have hh : Integrable (fun z => R z-G) (P₀) := hr.sub (integrable_const G)
  rw [integral_smul,T.integral_comp_comm hh]
  rw [integral_sub hr (integrable_const G),integral_const,measureReal_univ_eq_one,one_smul]
  rfl

theorem normalizer_continuous (hA : matrixCube Gₐ (1/8)) (i k : Grid 4) :
    Continuous (fun s => normalizer hA s i k) := by
  have ht (i : Grid 4) :
      Continuous (fun s => cutoffGreenSymbol (time s) ((matrixHeat Gₐ hA).ω i)) := by
    unfold cutoffGreenSymbol freeHeatSymbol time
    fun_prop (disch := exact ((matrixHeat Gₐ hA).pos i).ne')
  unfold normalizer
  exact ((ht i).mul (ht k)).inv₀ (fun s => (mul_pos
    (cutoffGreenSymbol_pos (time_pos s) ((matrixHeat Gₐ hA).pos i))
    (cutoffGreenSymbol_pos (time_pos s) ((matrixHeat Gₐ hA).pos k))).ne')

theorem cap_continuous : Continuous (h.capValue hj) := by
  have ht : Continuous (fun u : a.grid.arc j => -u.val) := continuous_subtype_val.neg
  have hG := (FixedTrack.short_cont (α₀)).comp ht
  have hh := (Gauge.Shot.channel 0 0).continuous.comp ((h.face_continuous hj).sub hG)
  have hc := (normalizer_continuous hₐ 0 0).comp ht
  exact (FixedTrack.time_cont.comp ht).mul (Complex.continuous_re.comp (hc.smul hh))

end PhiPlane
end Critical.Shield.Prescribed
