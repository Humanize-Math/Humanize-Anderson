import PaperAlignment.CommonPhiLocalPositive
import PaperAlignment.CommonPhiLocalPush

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Gauge.Shot (channel)
variable {κ C η : ℝ}



open Micro
local notation "f₀" => Mass.unitVector

theorem price_distance (j : ℕ) :
    |h.barePrice j - h.barePrice 0| ≤ ‖h.bareMean j - h.bareMean 0‖ := by
  change |readMode (h.bareMean j) - readMode (h.bareMean 0)| ≤ _
  rw [←map_sub]
  exact (Complex.abs_re_le_norm _).trans (Gauge.Shot.channel_norm 0 0 _)

theorem mean_size (hj : j ≤ a.grid.k) :
    h.bareSize j ≤ 2*h.bareSize 0 +
      4*(q.setup.potential/a.startTime)*(h.barePrice j - h.barePrice 0) := by
  have hc := (h.bare_size_int (Nat.zero_le _)).const_mul (2:ℝ)
  have he := h.bare_integrable hj
  have he' := h.bare_integrable (Nat.zero_le _)
  have hd := (readMode.integrable_comp (he.sub he')).const_mul (4*(q.setup.potential/a.startTime))
  have hs := integral_mono (h.bare_size_int hj) (hc.add hd)
    (fun y => h.difference_size (restore W y) hj)
  rw [integral_add' hc hd,integral_const_mul,integral_const_mul,
    readMode.integral_comp_comm (he.sub he'),integral_sub' he he',map_sub] at hs
  exact hs

end PhiPlane
end Critical.Shield.Prescribed
