import PaperAlignment.CommonPhiView
import PaperAlignment.CommonPrescribedSpeed

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Interior
variable (h : Interior a L x) (hₐ : matrixCube Gₐ (1/8)) {j : ℕ}

open Classical in
def phiPath (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (v : State) (u : ℝ) :
    Exposure (Space Ω) hₐ s (10*q.setup.δ) :=
  if k : Allowed a (L+u) (along x v u) then k.phiView hₐ hj hs else h.allowed.phiView hₐ hj hs

theorem phiPathOfAllowed (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (u : ℝ)
    (hu : Allowed a (L+u) (along x v u)) :
    h.phiPath hₐ hj hs v u = hu.phiView hₐ hj hs := by rw [phiPath,dif_pos hu]

theorem phiPathZero (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (v : State) :
    h.phiPath hₐ hj hs v 0 = h.allowed.phiView hₐ hj hs := by
  have hu : Allowed a (L + 0) (along x v 0) := by
    rw [add_zero,along_zero h.coupling]
    exact h.allowed
  have he (A : ℝ) (y : State) (k : Allowed a A y) (ha : A = L) (hy : y = x) :
      k.phiView hₐ hj hs = h.allowed.phiView hₐ hj hs := by
    subst A y
    rfl
  rw [h.phiPathOfAllowed hₐ hj hs 0 hu]
  exact he _ _ hu (add_zero _) (along_zero h.coupling _)

theorem phiPathSymbol (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) (v : State) :
    ∀ᶠ u in 𝓝 (0:ℝ), ∃ g : matrixCube (G (x+u • v)) (1/8),
      (h.phiPath hₐ hj hs v u).bare.ref.D = (matrixKinetic (G (x+u • v)) g).D := by
  filter_upwards [h.open_ray v] with u hu
  rw [h.phiPathOfAllowed hₐ hj hs u hu.allowed,← along_principal]
  exact hu.allowed.phiSymbol hₐ j

#print axioms phiPathSymbol
end Interior

namespace Position
variable {w : Input} (h : Position a w)

theorem phiIdentify (g : Allowed a L x) (he : -w.1 = L) (hx : w.2.1 = x) (hₐ : matrixCube Gₐ (1/8)) :
    h.allowed.phiStrip hₐ = g.phiStrip hₐ := by
  subst L x
  rfl

end Position

end Critical.Shield.Prescribed
