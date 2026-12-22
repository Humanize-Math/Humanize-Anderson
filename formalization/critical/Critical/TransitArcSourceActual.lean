import Critical.TransitArcSourceCourse
import Critical.TransitArcSourceView

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceActualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Low meanSize)
variable {rates : Contact.Rates} {tail : TailRange}

def OrdinaryLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) {j : ℕ}, j ≤ g.grid.k →
    ∀ {t : ℝ}, t ∈ g.grid.arc j → t ≤ -(2*β)*M →
      radiusTime t*‖Cubic.Feed.Z law₀ (h.records s₀ X j t) 0‖ ≤ meanSize (Tangent.Origin.root N) ∧
      ∀ k, Low k → ‖Cubic.Feed.Z law₀ (h.records s₀ X j t) k -
        Cubic.Feed.Z law₀ (h.records s₀ X j t) 0‖ ≤ meanSize (Tangent.Origin.root N)

theorem ordinary_laws (hc : PeelControl W φ q m 2 B J rates tail) (d : Family m)
    (hR : 0 ≤ R) (hr : 5*R ≤ rates.height φ β J) :
    ∀ᶠ N in atTop, OrdinaryLaw W φ m B J R N := by
  filter_upwards [hc.low_course d,Tangent.Origin.grows.eventually (eventually_ge_atTop (320*R))]
    with N he hn M θ g x u p hi hx h s₀ X j hj t ht hu
  refine ⟨h.ordinary_mass s₀ X hj ht hi hx p hR hn,?_⟩
  intro k hk
  rw [h.ordinary_contrast s₀ X hj ht k]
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
  have ho : ObservedRecord W φ q m 2 B J rates (g.sample x) ((g.sample x).r.k-1) := by
    refine ⟨g.valid hx,fun l hl => hi.trusted l (hl.trans_le (Nat.sub_le _ _)),?_⟩
    intro l hl z hz
    exact (hi.bound l ((Nat.le_of_lt_succ hl).trans (Nat.sub_le _ _)) z hz).trans_le
      (mul_le_mul_of_nonneg_right hr (g.sample x).i.variance_pos.le)
  refine he (a:=g.sample x) ?_ ?_ ho j hj' t ht' ?_ k hk
  · rw [g.at_length]
    exact p.low
  · rw [g.at_length]
    rfl
  · rwa [g.at_length]

end Room
end Gauge
end Critical.Shield.Method.Vary
