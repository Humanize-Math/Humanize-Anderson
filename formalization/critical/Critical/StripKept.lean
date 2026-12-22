import Critical.StripTube

/-! Continuation takes place on a concrete closed set. At a switch the
incoming point is the outgoing physical point of the previous arc. -/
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

local notation "active" => Active W φ m B J R y p x
local notation "kept" => Kept W φ m B J R y p x

theorem Tube.arc (h : Tube W φ m B J R N) (hf : r.Follows p)
    (hy : y ≤ -β*L) (hj : j < p.n) :
    ArcData W φ m B (2*J) R y (p.time j) (p.time (j+1)) (p.piece x j) := by
  obtain ⟨n,hs,_⟩ := hf.2.2 _ hj
  have hh := p.start.ge.trans (p.order (Nat.zero_le j))
  have hl := (p.order (show j+1 ≤ p.n from hj)).trans_eq p.stop
  exact ⟨p.continuous_time _ _,⟨n,hs⟩,
    hy.trans (mul_le_mul_of_nonpos_left (by linarith only [hh]) (neg_nonpos.mpr q.beta.le)),
    fun M hM => h.gauges M (by linarith only [hl,hM]),h.radius,
    mul_pos (by norm_num) h.mass⟩

theorem CheckAt.first (h : CheckAt s x J R y i)
    (ha : p.Before active j) : active j (p.time j) := by
  unfold Active
  rw [p.left]
  cases j with
  | zero =>
    rw [p.start,neg_neg,p.initial]
    exact h.zone
  | succ j =>
    have he := ha j (Nat.lt_succ_self j) _ (right_mem_Icc.mpr (p.le j))
    unfold Active at he
    rwa [p.right] at he

theorem CheckAt.kept_first (h : CheckAt s x J R y i)
    (ha : p.Before kept j) : kept j (p.time j) := by
  have he : p.Before active j := fun l hl t ht => (ha l hl t ht).2
  exact ⟨he,h.first he⟩

theorem Tube.closed (h : Tube W φ m B J R N) (hf : r.Follows p)
    (hy : y ≤ -β*L) (hx : CheckAt s x J R y i) (hj : j < p.n) :
    IsClosed {t ∈ p.arc j | kept j t} := by
  by_cases ha : p.Before active j
  · have hh := (h.arc (x := x) hf hy hj).closed (hx.first ha)
    simp only [Kept,ha,true_and]
    exact hh
  simp only [Kept,ha,false_and,and_false,setOf_false,isClosed_empty]

end Critical.Shield.Method.Vary
