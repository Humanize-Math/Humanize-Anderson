import PaperAlignment.CommonPhiMicroSeed

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {j : ℕ}

def microPrice (q : Plan β) (A Cₘ : ℝ) :=
  (1 + 2*(10*q.setup.δ) + (1+q.setup.g)) * (48*A+64*Cₘ)/(10*q.setup.δ)

theorem microPrice_nonneg (q : Plan β) (hA : 0 ≤ A) (hC : 0 ≤ Cₘ) :
    0 ≤ microPrice q A Cₘ := by
  have hd := q.setup.pos
  have hg := q.setup.ratio
  unfold microPrice
  positivity

include hs in
theorem physical_second (hA : 0 ≤ A) (hB : 1 ≤ B) (hC : 0 ≤ Cₘ)
    (hj : j < terminalFace a) (hj' : j < a.grid.k) :
    (Gauge.Shot.channel 0 0 ((η₀).faceSecond hj')).re / (a.grid.t (j+1))^2 ≤
      1 + microGrowth q ^ j * microPrice q A Cₘ/n := by
  have hn := a.pos
  let D := (48*A+64*Cₘ)/n
  have hD : 0 ≤ D := by unfold D; positivity
  have h₀ := (u.scaled_seed hs hB hC).trans (show 64*Cₘ/n ≤ D from
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hn.le)
  have he : 48*A/n ≤ D :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn.le
  have hb : (η₀).BothFaces (j+1) D := by
    intro k hk hk'
    have hh := u.scaled_faces hs hA hj k hk hk'
    exact ⟨hh.1.trans he,hh.2.trans he⟩
  refine ((η₀).bounded_second hj' hD h₀ hb).trans (add_le_add le_rfl ?_)
  have hd := q.setup.pos
  refine (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hD (one_le_pow₀ (growth_one q) (n:=j))) (by positivity)) le_rfl)
    (by positivity)).trans_eq ?_
  unfold D microPrice
  ring

end AnchorSite
end Critical.Shield.Prescribed
