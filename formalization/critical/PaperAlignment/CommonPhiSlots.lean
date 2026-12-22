import PaperAlignment.CommonPhiTangent
import Critical.TangentThirdSample

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiSlotsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Mode₄" => Grid 4
variable (hs : -s ∈ a.grid.arc j) (r₀ : ℝ)

/-! Each physical Fourier coefficient is formed before summation.
This avoids assuming that an unsmoothed differential insertion is
bounded on the entire Hilbert space. -/

def normalizer (hₐ : matrixCube Gₐ (1/8)) (s : ℝ) (i k : Mode₄) : ℝ :=
  (cutoffGreenSymbol (time s) ((matrixHeat Gₐ hₐ).ω i) *
    cutoffGreenSymbol (time s) ((matrixHeat Gₐ hₐ).ω k))⁻¹

def forwardMap (z : ℕ → Ω) : Bloc →ₗ[ℝ] UnitTorusOperator :=
  (h.tangentMap hj hs z).comp (Method.Vary.forward r₀ w.2.1.2.1)

def slots : Cubic.System (ℕ → Ω) Bloc where
  sample i k z := normalizer hₐ s i k • Gauge.Shot.channel i k
    ((h.exposure hj hs).resolved z - (α₀).shortGreen s)
  change i k := LinearMap.pi fun z => by
    classical
    exact if z ∈ h.safeSet j then
      (normalizer hₐ s i k • (Gauge.Shot.channel i k).toLinearMap).comp (h.forwardMap hj hs r₀ z)
      else 0

theorem change_apply (i k : Mode₄) (X : Bloc) (z : ℕ → Ω) :
    (h.slots hj hs r₀).change i k X z =
      (h.safeSet j).indicator (fun z => normalizer hₐ s i k • Gauge.Shot.channel i k
        (h.forwardMap hj hs r₀ z X)) z := by
  classical
  by_cases hz : z ∈ h.safeSet j <;> simp [slots,hz]

theorem slots_good {Y : ℝ} (p : a.Account Y) (hw : ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u) :
    (h.slots hj hs r₀).Good (P₀) := by
  constructor
  · intro i k
    let G := (α₀).shortGreen s
    let c := normalizer hₐ s i k
    have hr : StronglyMeasurable (h.exposure hj hs).resolved :=
      (h.exposure hj hs).strong
        ((h.allowed.phiStrongPre hₐ j).comp_measurable (restore_measurable W))
    have ht : StronglyMeasurable (fun z => Gauge.Shot.channel i k
        ((h.exposure hj hs).resolved z - G)) :=
      (Gauge.Shot.channel i k).continuous.comp_stronglyMeasurable
        (hr.sub stronglyMeasurable_const)
    refine ⟨(ht.const_smul c).aestronglyMeasurable,‖c‖*(time s/(δ₀)+‖G‖),fun z => ?_⟩
    change ‖c • Gauge.Shot.channel i k ((h.exposure hj hs).resolved z - G)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((Gauge.Shot.channel_norm _ _ _).trans
      ((norm_sub_le _ _).trans (add_le_add (h.exposure hj hs |>.bound z) le_rfl))) (norm_nonneg _)
  · intro i k X
    have hi : IntegrableOn (fun z => h.forwardMap hj hs r₀ z X) (h.safeSet j) (P₀) :=
      h.integrable_tangent hj hs p hw (Method.Vary.forward r₀ w.2.1.2.1 X)
    rw [show (h.slots hj hs r₀).change i k X = _ from funext (h.change_apply hj hs r₀ i k X)]
    exact (integrable_indicator_iff (h.safeSet_meas hj)).mpr
      (((Gauge.Shot.channel i k).integrable_comp hi).smul _)

end PhiPlane
end Critical.Shield.Prescribed
