import PaperAlignment.CommonPhiColumnAverages
import PaperAlignment.CommonPhiCapValue

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiZeroCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

def faceZero (hj : j < a.grid.k) :=
  (Gauge.Shot.channel 0 0 (h.faceMean hj.le (arcEnd a j))).re / (τ)

private theorem from_cap {t c A x y : ℝ} (ht : 0 < t) (hc : 0 < c) (hu : c ≤ t)
    (hy : y ≤ t) (hh : |t*((c*c)⁻¹*(x-y))| ≤ A) : x/t ≤ 1+A := by
  have ha := (abs_nonneg _).trans hh
  have he : x-y ≤ A*t := by
    have hh' := (le_abs_self _).trans hh
    rw [mul_left_comm, inv_mul_le_iff₀ (mul_pos hc hc)] at hh'
    have h₀ := mul_le_mul_of_nonneg_right (mul_self_le_mul_self hc.le hu) ha
    apply le_of_mul_le_mul_left _ ht
    exact (hh'.trans h₀).trans_eq (by ring)
  rw [div_le_iff₀ ht]
  linarith only [hy,he]

theorem faceZero_le {A : ℝ} (hc : |h.capValue hj.le (arcEnd a j)| ≤ A) :
    h.faceZero hj ≤ 1+A := by
  let s := -(arcEnd a j).val
  let K := (α₀).shortGreen s
  let c := cutoffGreenSymbol (time s) ((α₀).ω 0)
  have he : time s = (τ) := by
    change time (-a.grid.logPoint (j+1)) = _
    rw [a.grid.logPoint_time,min_eq_left hj]
  have hc' : 0 < c := cutoffGreenSymbol_pos (time_pos _) ((α₀).pos 0)
  have hu : c ≤ time s := cutoffGreenSymbol_le_time ((α₀).pos 0)
  have hk : ‖K‖ ≤ time s := torusFourierMultiplier_norm_le _ _ _
  have hy : (Gauge.Shot.channel 0 0 K).re ≤ time s :=
    (Complex.re_le_norm _).trans ((Gauge.Shot.channel_norm _ _ _).trans hk)
  unfold faceZero
  rw [← he]
  apply from_cap (time_pos s) hc' hu hy
  rw [capValue,map_sub,Complex.smul_re,Complex.sub_re,smul_eq_mul] at hc
  exact hc

/-- Deviation from the mean at the zero Fourier mode, in the same
scale as the normalized first scalar. -/
def faceOscillation (hj : j < a.grid.k) (v : UnitTorusL2) :=
  Annular.entry v (h.faceMean hj.le (arcEnd a j)) / (τ) - h.faceZero hj*‖v‖^2

theorem first_oscillation {A : ℝ} (hc : |h.capValue hj.le (arcEnd a j)| ≤ A)
    (v : UnitTorusL2) :
    h.firstValue hj v ≤ h.faceOscillation hj v + A*‖v‖^2 := by
  unfold firstValue faceOscillation
  linarith only [mul_le_mul_of_nonneg_right (h.faceZero_le hj hc) (sq_nonneg ‖v‖)]

end PhiPlane
end Critical.Shield.Prescribed
