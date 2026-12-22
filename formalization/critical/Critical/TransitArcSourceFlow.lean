import Critical.TransitArcSourceBands
import Critical.TransitArcOriginForce

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceFlowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


local notation "a₀" => Readout.reference h.data

def massAdjust (s₀ : ℝ) (X : Bloc) (L : Coordinates.Kinetic) (n : ℕ) (u : ℝ) :=
  (Cubic.Feed.mark law₀ a₀ u (h.records s₀ X n u)).re • L

def massRate (s₀ : ℝ) (X : Bloc) (L : Coordinates.Kinetic) (n : ℕ) (u : ℝ) :=
  (Cubic.Feed.speedAt law₀ a₀ u (h.records s₀ X n u)).re • L

include hw in
theorem massAdjust_deriv (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc) (L : Coordinates.Kinetic)
    {n : ℕ} (hn : n ≤ g.grid.k) (hu : u ∈ g.grid.arc n) :
    HasDerivAt (h.massAdjust s₀ X L n) (h.massRate s₀ X L n u) u := by
  have hh := Cubic.Feed.zero_of_active (h.active hn hu) (h.safe_meas hn)
    (h.finite_jet hw hn (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hn hu)
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hh.derivative).smul_const L

include hw in
theorem adjusted_bound (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    {n : ℕ} (hn : n ≤ g.grid.k) (hu : u ∈ g.grid.arc n) (ht : radiusTime u ≤ 1)
    {Q G D : ℝ} (hd : 0 ≤ D)
    (hmn : Cubic.Feed.Means law₀ u (h.records s₀ X n u) L Q G)
    (hcv : Cubic.Feed.Covariances law₀ a₀ u (h.records s₀ X n u) L D) :
    ‖h.kineticForce s₀ X n u - h.massRate s₀ X L n u‖ ≤
      128*Stay.traceMass*D + 2*Cubic.Feed.edgePrice (radiusTime u) Q G ‖L‖ :=
  (Cubic.Feed.series_of_active (h.active hn hu) (h.safe_meas hn)
    (h.finite_jet hw hn (forward s₀ x.2.1 X))
    (h.records_balanced hm s₀ X hn hu)).projected ht hd hmn hcv

theorem massAdjust_bound {s₀ Q G : ℝ} {X : Bloc} {n : ℕ}
    (hmn : Cubic.Feed.Means law₀ u (h.records s₀ X n u) L Q G) :
    ‖h.massAdjust s₀ X L n u‖ ≤ 2*Q*‖L‖ := by
  rw [massAdjust,_root_.norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (Cubic.Feed.mark_bound (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmn.mass zero_le_two))) (norm_nonneg _)

end Room
end Gauge
end Critical.Shield.Method.Vary
