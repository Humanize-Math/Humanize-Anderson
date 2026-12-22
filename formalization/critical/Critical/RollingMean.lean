import Critical.RollingCommon
import Critical.RollingSwitch
import Critical.RollingPrice

/-! The integer switch of the physical mean follows from the same
two schedules as the height comparison. No cost is multiplied by
an inverse microscopic or terminal time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 145000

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

open Reset (IncomingFacts)

theorem switch_mean (h : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (he : M = (⌊A⌋₊:ℝ)+1) (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -β*M) (ht : g.grid.logPoint 0 ≤ y)
    (hr : 40 ≤ R) (hv : Through (v.sample x) P y R) :
    |v.meter M x y - g.meter M x y| ≤ Real.exp (-(β*M)/60) := by
  have hl := (Nat.lt_floor_add_one A).le.trans_eq he.symm
  have hh : y ≤ g.grid.logPoint g.grid.k := by
    have hh := hy.trans (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le))
    exact hh.trans_eq (final_radius (g.rolling M x)).symm
  obtain ⟨i,y₁,hi,hy₁,h₁⟩ := g.rolling_fixed hx hl he.le ht hh
  obtain ⟨k,hk⟩ := g.earlier_face (x := x) v hl hi.inside hy
  obtain ⟨j,y₂,hj,hy₂,h₂⟩ := v.actual_fixed hx hk
  have hp := switch_prefix (g := g) h hn he hx hy hr hv hi.bound
  rw [h₁,h₂,abs_sub_comm]
  exact h.fixed hn he g v x hx hy hi hj hv hp hy₁ hy₂

theorem crossing_at (h : IncomingFacts W φ m B J R N)
    (hn : 0 < N) (hb : 2*β ≤ 1) (hl : L ≤ 2*N)
    (hr : 40 ≤ R) (hc : r.c ≤ β/60) :
    CrossingAt W φ m B J R N L r := by
  constructor
  intro M A ha ham hm he v g z hz ht
  have h₀ := g.grid_start hb (by linarith only [ha,hl] : L ≤ 2*A)
  have hy := mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr q.beta.le)
  refine (switch_mean h ha he g v hz hy h₀ hr ht).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le r.basic.1)
  have hsmall := mul_le_mul_of_nonneg_right hc hn.le
  have hinc := mul_le_mul_of_nonneg_left (ha.trans ham) q.beta.le
  exact Real.exp_le_exp.mpr (by linarith only [hsmall,hinc])

end Critical.Shield.Method.Vary
