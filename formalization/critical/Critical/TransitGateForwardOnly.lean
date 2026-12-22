import Critical.TransitGateRoute

/-! One-way transport needs the smaller clock bound but no reverse margin. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateForwardOnlyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {U : ℝ} {p : StripChain State (-U) (-K)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}


variable {H T : ℝ} {w : State}

def GateForward (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L V H T : ℝ)
    (x z : State) (d : ℕ) : Prop :=
  ∀ {r : Rules} {ζ E : ℝ}, GateRules W φ m B J R N L ζ 1 V r →
    GateAt W φ m.half B R (-β*N) ζ E H x → (d:ℝ)*(V*(N+1))+E ≤ 1 →
    GateAt W φ m.half B R (-β*N) ζ ((d:ℝ)*(V*(N+1))+E) T z

theorem GateSight.forward (o : GateSight W φ m B J R K r)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : U ≤ 2*K)
    (hab : i ≤ j) (hj : j ≤ p.n) (hi : p.time i = -H) (ht : p.time j = -T)
    (hspeed : cost r K ≤ V) (hm : N ≤ T) (hM : N ≤ (4/3)*K)
    (hu : H ≤ L) (hH : L ≤ 2*N)
    (hfix : N ≤ K ∨ ∃ b : ℕ, N = b)
    (hs : ∀ l < p.n, ∀ t ∈ p.arc l, Trajectory.Body.Safe (β/2) J (-t) (p.piece x l t)) :
    GateForward W φ m B J R N L V H T (p.node x i) (p.node x j) (j-i) := by
  rw [← neg_neg H,← neg_neg T,← hi,← ht]
  intro s ζ E h
  refine h.run_forward hab ?_ (fun _ _ h => hs _ (h.trans_le hj))
  intro l hl' hj'
  apply o.arc hf hb hl (hj'.trans_le hj) hspeed _ hM _ hH hfix
  · exact hm.trans (by rw [← neg_neg T,← ht]; exact neg_le_neg (p.order hj'))
  · exact le_trans (neg_le_neg (p.order hl')) (by rw [hi,neg_neg];exact hu)

end Critical.Shield.Method.Vary
