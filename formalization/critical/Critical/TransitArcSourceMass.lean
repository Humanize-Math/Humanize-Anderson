import Critical.TransitArcSourceValue
import Critical.TransitArcSourceFee
import Critical.TransitFlatActive
import Critical.OriginJetPlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceMassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (meanSize)

theorem ordinary_mass (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (p : Fit N M θ) (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N) :
    radiusTime y * ‖Cubic.Feed.Z law₀ (h.records s₀ X j y) 0‖ ≤
      meanSize (Tangent.Origin.root N) := by
  obtain ⟨hk,ht⟩ := g.mesh_indices x
  have ha : y ∈ (g.sample x).r.arc j := by
    change y ∈ (g.mesh x).arc j
    unfold Mesh.arc Mesh.logPoint
    rwa [← hk,← ht]
  have hv : (g.sample x).i.variance = x.2.1^2 := by
    change (record g.pos x).g ^ 2 = x.2.1^2
    rw [(values g.pos x hx.toInside).2.1]
  rw [h.ordinary_height s₀ X hj hy]
  refine (hi.bound j (hj.trans_eq hk) y ha).le.trans ?_
  have hd : h.data.g = x.2.1 := (values h.pos x h.inside).2.1
  have hg := (h.plate_strength (plate_at_base hx) p).2.1
  rw [hd] at hg
  rw [hv]
  have hp := p.positive
  have hr : 1 ≤ Tangent.Origin.root N := Real.one_le_rpow hp.le (by norm_num)
  have he := zero_lt_one.trans_le hr
  have hh : 320*R ≤ Tangent.Origin.root N^25 := hN.trans (le_self_pow₀ hr (by decide))
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 5*R)).trans ?_
  rw [meanSize,← mul_div_assoc,div_le_div_iff₀ g.pos (pow_pos he 75),one_mul]
  refine le_trans ?_ p.low
  have hf := mul_le_mul_of_nonneg_right hh (pow_nonneg he.le 75)
  rw [← pow_add,show 25+75 = 100 by decide,hundred (zero_lt_one.trans_le hp.le)] at hf
  linarith only [hf]

end Room
end Gauge
end Critical.Shield.Method.Vary
