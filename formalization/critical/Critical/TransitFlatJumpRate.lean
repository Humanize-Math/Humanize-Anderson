import Critical.TransitFlatChange
import Critical.StripRayFromPath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


namespace Room



open Outer.Residual
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {x' : State} {ρ D₁ H : ℝ}

theorem Changes.jump {h : g.Room (-A,x,0)} {h' : g.Room (-A,x',0)}
    {hj : j < g.grid.k}
    {hl : -β*A ∈ g.grid.arc j} {hr : -β*A ∈ g.grid.arc (j+1)}
    (hc : h.Changes h' hj hl hr ρ D₁ H) (hρ : 0 < ρ)
    (ht : g.grid.logPoint (j+1) = -β*A) :
    |g.jumpAt j x' - g.jumpAt j x| ≤ ρ * (q.setup.M * (9*D₁*H)) := by
  have he : radiusTime (-β*A) = g.grid.t (j+1) := by
    rw [← ht,radiusTime,Mesh.logPoint,min_eq_left hj,
      Real.exp_log (Real.sqrt_pos.mpr (g.grid.pos _)),Real.sq_sqrt (g.grid.pos _).le]
  have hp := g.grid.pos (j+1)
  rw [h'.jump_insert hj ht,h.jump_insert hj ht,neg_sub_neg,abs_sub_comm,← mul_sub,abs_mul,he,
    abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (hc.bound hρ) hp.le).trans_eq ?_
  · rw [abs_of_nonneg (div_nonneg q.setup.nonneg hp.le)]
    field_simp

def SmallChanges (h : g.Room (-A,x,0)) (hj : j < g.grid.k)
    (ht : g.grid.logPoint (j+1) = -β*A) (x' : State) (ρ : ℝ) : Prop :=
  let hl : -β*A ∈ g.grid.arc j := by rw [← ht]; exact g.grid.arc_right _
  let hr : -β*A ∈ g.grid.arc (j+1) := by rw [← ht]; exact g.grid.arc_left _
  ∃ (h' : g.Room (-A,x',0)) (D H : ℝ),
    h.Changes h' hj hl hr ρ D H ∧ q.setup.M * (9*D*H) ≤ 1

theorem jump_rate {X : ℝ → State} {V : ℝ} (h : g.Room (-A,X t,0))
    (hj : j < g.grid.k) (ht : g.grid.logPoint (j+1) = -β*A) (hv : 0 ≤ V)
    (hc : ∀ ε > (0:ℝ), ∀ᶠ u in 𝓝[>] t, h.SmallChanges hj ht (X u) ((u-t)*(V+ε))) :
    Trajectory.RightSlope (fun s => g.jumpAt j (X s)) t V := by
  intro ε he
  filter_upwards [hc ε he,self_mem_nhdsWithin] with u hu hl
  obtain ⟨h',D,H,hg,hk⟩ := hu
  have h₁ : 0 < u-t := sub_pos.mpr hl
  have h₂ : 0 < (u-t)*(V+ε) := by positivity
  rw [abs_div,abs_of_pos h₁,div_le_iff₀ h₁,mul_comm (V+ε)]
  exact (hg.jump h₂ ht).trans (mul_le_of_le_one_right h₂.le hk)

end Room
end Gauge
end Critical.Shield.Method.Vary
