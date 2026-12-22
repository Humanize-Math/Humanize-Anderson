import Critical.TransitArcSourceActual
import Critical.TransitArcGainSymmetry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGainMomentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem ordinary_sharp (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (p : Fit N M θ) (hR : 0 ≤ R) :
    radiusTime y * ‖Cubic.Feed.Z law₀ (h.records s₀ X j y) 0‖ ≤ 320*R/N := by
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
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 5*R)).trans ?_
  rw [← mul_div_assoc]
  have hp := zero_lt_one.trans p.positive
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 5*R*64) hp p.low).trans_eq (by ring)

def ReflectedLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) :=
  ∀ {M θ J R : ℝ} {g : Gauge W φ m B M} {x : State} {u : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ {j : ℕ}, j ≤ g.grid.k → ∀ {t : ℝ}, t ∈ g.grid.arc j → t ≤ -(2*β)*M →
      ∀ k, g.observedMean x j t (-k) = g.observedMean x j t k

theorem reflected_laws (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ReflectedLaw W φ m B N := by
  filter_upwards [reflected_course W φ m B] with N he M θ J R g x u p hi hx j hj t ht hu k
  have hlt : j < g.grid.k := by
    refine lt_of_le_of_ne hj (fun h₀ => ?_)
    rw [h₀,g.grid.last_arc,mem_singleton_iff] at ht
    have hh : g.grid.logPoint g.grid.k = -β*M := by
      rw [Mesh.logPoint,min_self,g.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
      ring
    linarith only [hu,ht,hh,mul_pos q.beta g.pos]
  obtain ⟨h₀,h₁⟩ := g.mesh_indices x
  have hj' : j < (g.sample x).r.k := hlt.trans_eq h₀
  have ht' : t ∈ (g.sample x).r.arc j := by
    change t ∈ (g.mesh x).arc j
    unfold Mesh.arc Mesh.logPoint
    rwa [← h₀,← h₁]
  refine he (a:=g.sample x) ?_ ?_ (g.valid hx)
    (fun l hl => hi.trusted l (hl.trans_le (Nat.sub_le _ _))) j hj' t ht' ?_ k
  · rw [g.at_length]
    exact p.low
  · rw [g.at_length]
    rfl
  · rwa [g.at_length]

end Room
end Gauge
end Critical.Shield.Method.Vary
