import PaperAlignment.CommonPhiWalkJump
import PaperAlignment.CommonPhiBandPhysical

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiWalkPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def walkPrice (q : Plan β) (A Cₘ : ℝ) := (2+q.setup.g)*(48*A)+64*Cₘ

include hs hj in
theorem physical_walk (hA : 0 ≤ A) (hB : 1 ≤ B) (hC : 0 ≤ Cₘ) :
    (∫ y, costAt (δ₀) (τ) ((η₀).inverseAt hj' y) ∂(P₀)) ≤
      (2*(j:ℝ)+1+1)^2 * (walkPrice q A Cₘ/n) ∧
    Integrable (fun y => costAt (δ₀) (τ) ((η₀).inverseAt hj' y)) (P₀) := by
  let D := 48*A/n
  let X := walkPrice q A Cₘ/n
  have hn := a.pos
  have hg := q.setup.ratio
  have hD : 0 ≤ D := by unfold D; positivity
  have he : X = (2+q.setup.g)*D + 64*Cₘ/n := by unfold X D walkPrice; ring
  have hX' : (2+q.setup.g)*D ≤ X := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  have hX : D + a.grid.t 0*(η₀).barePrice 0 ≤ X := by
    rw [he]
    exact add_le_add (le_mul_of_one_le_left hD (by linarith only [hg]))
      (u.scaled_seed hs hB hC)
  have hf (k : ℕ) (hk : k < j) : k+1 < a.grid.k := (Nat.succ_le_of_lt hk).trans_lt hj'
  have hu (k : ℕ) (hk : k < j) (hi : k ≤ a.grid.k) :
      |(η₀).capValue hi (arcEnd a k)| ≤ D :=
    (u.earlier_caps hs (hk.trans hj) (hk.trans hj') hA).1
  have hv (k : ℕ) (hk : k ≤ j) (hi : k ≤ a.grid.k) :
      |(η₀).capValue hi (arcStart a k)| ≤ D :=
    (u.earlier_caps hs (hk.trans_lt hj) (hk.trans_lt hj') hA).2
  have hl := (η₀).track_left hj'.le hf hX hX' hD hu hv
  obtain ⟨hl',hr⟩ := u.earlier_caps hs hj hj' hA
  rw [(η₀).inverseAt_eq]
  exact (η₀).track_arc (L:=2*(j:ℝ)+1) hj' (u.earlier_full hj) (by positivity) hl' hr hX' hl

include hs hj in
theorem walk_band (hA : 0 ≤ A) (hB : 1 ≤ B) (hC : 0 ≤ Cₘ) :
    (δ₀) * (∫ y, bandDefect (α₀) (τ) i.ε n ((η₀).inverseAt hj' y) ∂(P₀)) ≤
      (2*(j:ℝ)+1+1)^2 * (walkPrice q A Cₘ/n) := by
  obtain ⟨hh,hi⟩ := u.physical_walk hs hj hj' hA hB hC
  rw [←integral_const_mul]
  refine (integral_mono ((u.physical_band hs hj hj' hA).1.const_mul (δ₀)) hi ?_).trans hh
  intro y
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) q.setup.pos.le)
  exact (bandDefect_le _ _ _ _ _).trans_eq (sub_add_cancel _ _)

end AnchorSite
end Critical.Shield.Prescribed
