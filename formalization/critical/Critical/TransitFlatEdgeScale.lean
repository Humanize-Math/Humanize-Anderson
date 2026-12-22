import Critical.TransitFlatEdgeMoments

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The factor 1/t from the mask insertion cancels the observation time.
The mask estimate has twice the exponential rate of the fourth-moment allowance. -/
theorem edge_scale (q : Plan β) :
    ∀ᶠ A in atTop, 2*Real.exp (-β*A) ≤ Real.exp (-(β/4)*A)^2 ∧
      q.setup.M * (9*Real.exp (-(β/4)*A)*Real.exp ((β/8)*A)) ≤ 1 := by
  have hp := q.beta
  filter_upwards [eventually_ge_atTop (2/β),eventually_ge_atTop ((72*q.setup.M)/β)]
    with A ha hm
  constructor
  · have hh : 2 ≤ Real.exp (β/2*A) :=
      le_trans (by linarith only [(div_le_iff₀ hp).mp ha]) (Real.add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  · have hh : 9*q.setup.M ≤ Real.exp (β/8*A) :=
      le_trans (by linarith only [(div_le_iff₀ hp).mp hm]) (Real.add_one_le_exp _)
    calc
      _ = (9*q.setup.M)*Real.exp (-(β/8*A)) := by
        rw [show -(β/8*A) = -(β/4)*A+β/8*A by ring,Real.exp_add]
        ring
      _ ≤ Real.exp (β/8*A)*Real.exp (-(β/8*A)) :=
        mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

def EdgeTests (h : g.Room (-A,x,0)) (hj : j < g.grid.k)
    (ht : g.grid.logPoint (j+1) = -β*A) (x' : State) (ρ : ℝ) : Prop :=
  let hl : -β*A ∈ g.grid.arc j := by rw [← ht]; exact g.grid.arc_right _
  let hr : -β*A ∈ g.grid.arc (j+1) := by rw [← ht]; exact g.grid.arc_left _
  ∃ h' : g.Room (-A,x',0), h.EdgeMoments h' hj hl hr ρ
    (Real.exp (-(β/4)*A)) (Real.exp ((β/8)*A))

theorem edge_slope {X : ℝ → State} {V : ℝ} (h : g.Room (-A,X t,0))
    (hj : j < g.grid.k) (ht : g.grid.logPoint (j+1) = -β*A) (hv : 0 ≤ V)
    (hi : MeanPath.Interior (g.sample (X t)) P R u) (hx : Trajectory.Body.Safe β J A (X t))
    (hn : 1 ≤ A) (ha : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (h₁ : 2*Real.exp (-β*A) ≤ Real.exp (-(β/4)*A)^2)
    (h₂ : q.setup.M * (9*Real.exp (-(β/4)*A)*Real.exp ((β/8)*A)) ≤ 1)
    (hc : ∀ ε > (0:ℝ), ∀ᶠ s in 𝓝[>] t, h.EdgeTests hj ht (X s) ((s-t)*(V+ε))) :
    Trajectory.RightSlope (fun s => g.jumpAt j (X s)) t V := by
  refine h.jump_rate hj ht hv ?_
  intro ε he
  filter_upwards [hc ε he,self_mem_nhdsWithin] with s hs hl
  obtain ⟨h',hk⟩ := hs
  have h₃ : 0 < s-t := sub_pos.mpr hl
  exact ⟨h',_,_,hk.changes hi hx hn ha (by positivity) (Real.exp_pos _) (Real.exp_pos _) h₁,h₂⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
