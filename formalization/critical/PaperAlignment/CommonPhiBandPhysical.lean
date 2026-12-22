import PaperAlignment.CommonPhiGradient
import PaperAlignment.CommonPhiLowPhysical
import PaperAlignment.CommonPhiBandEnergy
import PaperAlignment.CommonPhiBandMean

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBandPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

variable {A Cₘ x₀ : ℝ} {M' : KineticMatrix} {c : ℝ}
  (u : AnchorSite a i (center i c M') Gₐ)
  (hs : Delayed.Site a A x₀ Cₘ i c Gₐ M')
local notation "η₀" => u.interior.phiPlane u.lower u.upper u.matrix


open PhiPlane Micro

open Alarm
variable {j : ℕ} (hj : j < terminalFace a) (hj' : j < a.grid.k)
local notation "τ" => a.grid.t (j+1)
local notation "α₀" => matrixHeat Gₐ u.matrix
local notation "δ₀" => 10*q.setup.δ
local notation "Q₁" => bandCharge (δ₀) (energyPrice q (2+1) B)

theorem energy_tail (y : ℕ → Ω) :
    highDefect (α₀) (τ) ((η₀).inverseAt hj' y) ≤
      bandDefect (α₀) (τ) i.ε n ((η₀).inverseAt hj' y) +
      Real.sqrt n * smoothed (α₀) (τ) ((η₀).inverseAt hj' y) + (Q₁)/n := by
  let Y := (η₀).faceValue hj'.le (arcEnd a j)
  let v := centeredRay Y y
  have ht : time (-(arcEnd a j).val) = (τ) := end_time hj'
  have hu : time (-(arcEnd a j).val) ≤ 1 := ht.trans_le (a.grid.unit _ hj')
  have he : (v:UnitTorusL2) = fluctuation (τ) ((η₀).inverseAt hj' y) := by
    have h' := centeredRay_coe Y y
    rw [ht] at h'
    rw [(η₀).inverseAt_eq]
    exact h'
  obtain ⟨hG,hh⟩ := (η₀).allowed.phiSymbol u.matrix j
  have hp : Principal Y.bare.ref := (η₀).principal_layer (restore W y) j
  have hv : ‖Y.bare.V y‖ ≤ energyPrice q (2+1) B/i.ε^2 :=
    ((η₀).allowed.phiBounded u.matrix hj'.le (restore W y)).trans u.potential_price
  have hx : i.ε^2 * free_energy v ≤ (Q₁) := energy_bound Y y hG hh hp hu i.positive hv
  have hd : i.ε^2/n*free_energy v ≤ (Q₁)/n := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hx a.pos.le
  have hw := (band_split (α₀) i.ε (a.grid.pos (j+1)) a.pos v).trans (add_le_add le_rfl hd)
  rw [he] at hw
  exact (sub_le_self _ (sq_nonneg _)).trans hw

include hs hj in
theorem physical_band (hA : 0 ≤ A) :
    Integrable (fun y => bandDefect (α₀) (τ) i.ε n ((η₀).inverseAt hj' y)) (P₀) ∧
    (∫ y, highDefect (α₀) (τ) ((η₀).inverseAt hj' y) ∂(P₀)) ≤
      (∫ y, bandDefect (α₀) (τ) i.ε n ((η₀).inverseAt hj' y) ∂(P₀)) +
        Real.sqrt n*(lowCost q*(48*A/n)) + (Q₁)/n := by
  obtain ⟨hi,hl⟩ := u.physical_low hs hj hj' hA
  exact band_mean ((η₀).inverseAt_integrable hj') (u.physical_high hs hj hj' hA).1 hi hl
    (u.energy_tail hj')

end AnchorSite
end Critical.Shield.Prescribed
