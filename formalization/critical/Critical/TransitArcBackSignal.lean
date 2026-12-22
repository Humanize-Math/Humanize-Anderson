import Critical.TransitArcBackScalar
import Critical.TransitArcSourceMass
import Critical.TangentFlowHermitian

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackSignalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open scoped ComplexConjugate
open Cubic.Feed (ZeroTest)
open TwoLoop.Return.Difference.Fourth

def massSignal (s₀ : ℝ) (X : Bloc) (n : ℕ) (u : ℝ) :=
  Cubic.paired law₀ (h.records s₀ X n u) 0

def massFeed (s₀ : ℝ) (X : Bloc) (n : ℕ) (u : ℝ) :=
  Cubic.force law₀ (Readout.reference h.data) u (h.records s₀ X n u) 0

include hw in
theorem massSignal_norm (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (t : ℝ) :
    ‖h.massSignal s₀ X j t‖ = ‖Cubic.Feed.B law₀ (h.records s₀ X j t) 0‖ := by
  let Z := Cubic.Feed.B law₀ (h.records s₀ X j t) 0
  have he : conj Z = Z := h.records_real hw hj s₀ X t 0
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  have hh : (Z.re : ℂ) = Z := Complex.ext rfl (by rw [Complex.ofReal_im]; linarith only [hi])
  rw [massSignal,Cubic.paired,even_zero]
  exact (Complex.norm_real Z.re).symm.trans (congrArg norm hh)

include hw in
theorem massSignal_deriv (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    HasDerivAt (h.massSignal s₀ X j) (h.massFeed s₀ X j y) y :=
  (h.active hj hy).paired_deriv (h.safe_meas hj) (h.finite_jet hw hj (forward s₀ x.2.1 X))
    (h.records_balanced hm s₀ X hj hy) 0

include hw in
theorem massFeed_price (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) (ha : 0 ≤ A)
    (hz : radiusTime y*‖Cubic.Feed.Z law₀ (h.records s₀ X j y) 0‖ ≤ 1/16)
    (hf : ZeroTest law₀ y (h.records s₀ X j y) A) :
    radiusTime y*‖h.massFeed s₀ X j y‖ ≤ A/4 + radiusTime y*‖h.massSignal s₀ X j y‖/4 := by
  have he := Cubic.Feed.series_of_active (h.active hj hy) (h.safe_meas hj)
    (h.finite_jet hw hj (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hj hy)
  rw [massFeed,Cubic.force,even_zero,Real.norm_eq_abs,h.massSignal_norm hw s₀ X hj y]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Alarm.Mass.pos y).le).trans
    (he.scalar ha hf hz)

end Room
end Gauge
end Critical.Shield.Method.Vary
