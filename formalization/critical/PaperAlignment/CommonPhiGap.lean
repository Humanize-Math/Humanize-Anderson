import PaperAlignment.CommonPhiBoxes

/-! Spectral gap for the prescribed physical recursion. The mask and
the local heat insertion are both computed with the prescribed matrix.
The initial field retains its own principal matrix at every layer. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact Alarm
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiGapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P

namespace Allowed
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))

theorem phi_geometry (z : Space Ω) : h.phiGeometry hₐ z := by
  let f := m.rawRule W a.grid (matrixHeat Gₐ hₐ) (⌊n⌋₊:ℝ)
  exact Phi.boxes f a.grid hₐ a.rolling_good.2.1.1 h.base z m
    (m.input W a.grid (⌊n⌋₊:ℝ)) (fun _ _ => rfl) a.width h.cube rfl
    (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _ z)

theorem physical_gap (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ n in atTop, ∀ {B L : ℝ} {a : Gauge W φ m B n} {x : State}
       (h : Allowed a L x) {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/8))
       (z : Space Ω),
      ∀ j ≤ a.grid.k, ∀ t, a.grid.t j ≤ t → t ≤ (1+10*q.setup.δ/2)*a.grid.t j →
      Screen.Lower (matrixHeat Gₐ hₐ) (Screen.form (((h.phiStrip hₐ).pre j).A z)) t
        (10*q.setup.δ) := by
  filter_upwards [phi_gap W φ m] with n he
  intro B L a x h Gₐ hₐ z
  exact he h hₐ z (h.phi_geometry hₐ z)

#print axioms phi_geometry
#print axioms physical_gap
end Allowed
end Critical.Shield.Prescribed
