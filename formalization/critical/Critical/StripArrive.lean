import Critical.StripReady

/-! The terminal estimate retains the stronger bounds used to start
the next stage of the descent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {F : ℕ → ℝ × State × State → ℝ} {U : ℕ → ℝ → Prop}
    {w : Gauge W φ m B N} {ξ H : ℝ}

theorem PairTests.arrive (h : PairTests s w x J R y u i p r U F)
    (hc : StripReady β H N r) (hf : r.Follows p)
    (hl : (4/3)*N ≤ L) (hl' : L ≤ 2*N) (he : |ξ| ≤ H)
    (hx : Balanced ξ r.accumulated r.δ L L x) (hg : Gain W φ m B J R A N r)
    (hy : y < -β*N) :
    Balanced ξ r.accumulated r.δ N N (p.node x p.n) ∧
      Trajectory.Body.Safe β J N (p.node x p.n) ∧
      Nonempty (Transfer (w.sample (p.node x p.n)) P R A u y) := by
  obtain ⟨ht,hb⟩ := h.close hc hf hl hl' he hx
  refine ⟨?_,ht.arrival hg hf hl' hy⟩
  have hh := Nat.sub_add_cancel hf.1
  have hj : p.n-1 < p.n := Nat.sub_lt hf.1 Nat.one_pos
  have hd : p.time (p.n-1+1) ∈ p.arc (p.n-1) := right_mem_Icc.mpr (p.le _)
  have ho := hb _ hj _ hd ((ht.gate hg (hf.2.1 x).count hl').reach hj hd)
  rw [p.right,hh,p.stop,neg_neg] at ho
  exact ho

end Critical.Shield.Method.Vary
