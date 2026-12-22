import PaperAlignment.CommonPhiPriorDomain

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- A deterministic smoothed free source. The reference correction is
evaluated at Gₐ while the free differential operator retains the true G. -/
def heatProbe (ha : 0 < α) (l : Direct.List) (hj : j < a.grid.k)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) (z₀ : Space Ω) : UnitTorusDomain :=
  let b := h.earlier hj i z₀ u
  (terminal_in_domain b.p.step.pos ha
    ((h.testWindow j i z₀).view.adjoint (l.probe r).asLp)).choose

theorem heatProbe_spec (ha : 0 < α) (l : Direct.List) (i : Fin (a.grid.tiles j).n)
    (r u : ℕ) (z₀ : Space Ω) :
    let b := h.earlier hj i z₀ u
    let x := h.heatProbe ha l hj i r u z₀
    (x:UnitTorusL2) = b.heat ha.le (l.probe r).asLp ∧
      ‖bareDomainOperator 1 x‖ ≤ (1+(α*b.s)⁻¹) *
        ‖(h.testWindow j i z₀).view.adjoint (l.probe r).asLp‖ := by
  intro b x
  exact (terminal_in_domain b.p.step.pos ha
    ((h.testWindow j i z₀).view.adjoint (l.probe r).asLp)).choose_spec

/-- Only one inverse column is random. Both test vectors are fixed before
sampling the Gaussian sequence. -/
def columnValue (t d c : ℝ) (x D : UnitTorusL2) (R : UnitTorusOperator) :=
  t * (⟪R D - x,D⟫_ℂ).re + d*(‖R D‖^2 - c)

theorem column_readout {t d c : ℝ} {a : RealAxis.HeatSymbol} {b : Kinetic} {δ : ℝ}
    (p : Medium a b t δ) (x : UnitTorusDomain) :
    t*(⟪(x:UnitTorusL2),p.effective x⟫_ℂ).re + d*(‖p.state x‖^2 - c) =
      columnValue t d c x (Alarm.diagonal a b t x) p.step.R := by
  rw [p.formula, p.solve]
  rfl

theorem probe_column (ha : 0 < α) (J : ℝ) (l : Direct.List)
    (i : Fin (a.grid.tiles j).n) (r u : ℕ) (z₀ : Space Ω) :
    let k := j-(u+1)
    let hk := (Nat.sub_le j (u+1)).trans_lt hj
    let f := (l.probe r).asLp
    let x := h.heatProbe ha l hj i r u z₀
    let t := a.grid.t (k+1)
    let D := Alarm.diagonal (α₀) (h.stage k).ref t x
    h.probeExcess ha J l hj i r u z =
      columnValue t ((δ₀)*Shadow.weight (δ₀) m.H J) (J*‖f‖^2)
        x D ((h.preFace hk).resolved z) := by
  intro k hk f x t D
  have he : (x:UnitTorusL2) = (h.earlier hj i z₀ u).heat ha.le f :=
    (h.heatProbe_spec hj ha l i r u z₀).1
  rw [h.probe_formula hj z ha J l i r u z₀,← he,← h.medium_readout hk z]
  exact column_readout (h.medium z k hk) x

end PhiPlane
end Critical.Shield.Prescribed
