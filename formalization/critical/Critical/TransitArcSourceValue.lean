import Critical.TransitArcSourceFlow
import Critical.TransitFlatEdge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceValueInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Physical Outer.Residual
open scoped ComplexConjugate
local notation "e" => torusOperatorMode 1

theorem ordinary_record (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k : Grid 4) (z : ℕ → Ω) :
    (h.records s₀ X j y k k).value z = (obs k ((h.contact hj hy).field z) : ℂ) := by
  let c := h.contact hj hy
  change ⟪e k,arcPotential c.a c.b y z (e k)⟫_ℂ = _
  have he := c.arc_field z
  rw [show -c.s = y from neg_neg _] at he
  rw [he]
  have hc : conj ⟪e k,c.field z (e k)⟫_ℂ = ⟪e k,c.field z (e k)⟫_ℂ := by
    rw [inner_conj_symm,c.field_symmetric]
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    exact show (⟪e k,c.field z (e k)⟫_ℂ).im = 0 by linarith only [hi]

theorem ordinary_mean (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k : Grid 4) :
    Cubic.Feed.Z law₀ (h.records s₀ X j y) k =
      (↑(∫ z, obs k ((h.contact hj hy).field z) ∂law₀) : ℂ) := by
  rw [Cubic.Feed.Z,Cubic.avg,← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall (h.ordinary_record s₀ X hj hy k))

theorem ordinary_height (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    radiusTime y * ‖Cubic.Feed.Z law₀ (h.records s₀ X j y) 0‖ =
      |heightAt (g.sample x) P j y| := by
  rw [h.ordinary_mean s₀ X hj hy,Complex.norm_real,Real.norm_eq_abs,
    h.face_height hj hy,abs_mul,abs_of_pos (Alarm.Mass.pos _)]

end Room
end Gauge
end Critical.Shield.Method.Vary
