import Critical.MeterPhysicalRow
import Critical.ClockDiagonalFrame

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)

open Lifts (MatrixData)
open Tangent.Match
variable (hw : ∀ᶠ u in 𝓝 w, g.Room u) (σ : ℝ)

theorem price_eq_factor (k : Grid 4) :
    p.modeFactor h k = p.factorAt h k := by
  have ht : (c₀).S = radiusTime y := by
    change Real.exp (- -y)^2 = _
    rw [neg_neg]
    rfl
  have ha : matrixSymbol h.data.G k = Meter.refSymbol (kinetic w.2.1) k := by
    rw [show h.data.G = G w.2.1 from (values _ _ h.inside).2.2]
    rfl
  rw [modeFactor,factorAt,ht,ha,← Meter.green_scalar (Mass.pos y) (room_small h).le k,
    inv_pow,div_inv_eq_mul,mul_comm]

theorem spectrum_physical (x : Tangent.Match.Velocity MatrixData) (k : Grid 4) :
    p.spectrum h hw σ x k =
      p.physicalRow h hw k (forward σ w.2.1.2.1 x) := by
  change p.factorAt h k * (∫ z in (E₀), obs k (p.forwardMap h σ z x) ∂ν₀) =
    ∫ z in (E₀), p.modeFactor h k *
      obs k (p.tangentMap h z (forward σ w.2.1.2.1 x)) ∂ν₀
  rw [p.price_eq_factor h,integral_const_mul]
  rfl

theorem variance_physical (x : Tangent.Match.Velocity MatrixData) :
    p.varianceRow h hw σ x = 2 * p.productRow h hw (forward σ w.2.1.2.1 x) := by
  rw [p.varianceRow_eq]
  congr 1
  change _ = ∫ z in (E₀), (p.observedMode 0 w z - ∫ u, p.observedMode 0 w u ∂ν₀) *
    (p.modeFactor h 0 * obs 0 (p.forwardMap h σ z x)) ∂ν₀
  simp_rw [p.price_eq_factor h,p.factorAt_zero h,one_mul,p.mode_eq 0 h]
  rfl

theorem mass_physical (x : Tangent.Match.Velocity MatrixData) :
    p.massRow h hw σ x = radiusTime y * p.physicalRow h hw 0 (forward σ w.2.1.2.1 x) := by
  rw [p.massRow_eq,p.spectrum_physical]
  congr 1
  change Real.exp (- -y)^2 = _
  rw [neg_neg]
  rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
