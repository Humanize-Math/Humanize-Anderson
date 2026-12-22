import Critical.TransitGateSight

/-! Composition at the non-dyadic stopping time. Both propagation directions
use the same number of arcs, so the two charges add without any reset. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateRouteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure GateRoute (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L V H T : ℝ)
    (x z : State) (d : ℕ) : Prop where
  up : ∀ {r : Rules} {ζ E : ℝ}, GateRules W φ m B J R N L ζ 1 V r →
    GateAt W φ m.half B R (-β*N) ζ E H x → (d:ℝ)*(V*(N+1))+E ≤ 1 →
    GateAt W φ m.half B R (-β*N) ζ ((d:ℝ)*(V*(N+1))+E) T z
  down : ∀ {r : Rules} {ζ E : ℝ}, GateRules W φ m B J R N L ζ 1 V r →
    GateAt W φ m.half B R (-β*N) ζ E T z → (d:ℝ)*(V*(N+1))+E ≤ 1 →
    GateAt W φ m.half B R (-β*N) ζ ((d:ℝ)*(V*(N+1))+E) H x

namespace GateRoute

theorem portion (hab : i ≤ j) (hi : p.time i = -H) (hj : p.time j = -T)
    (hf : ∀ l, i ≤ l → l < j → GateArc W φ m B J R N L V p l)
    (hs : ∀ l, i ≤ l → l < j → ∀ t ∈ p.arc l, GateState W φ m B J R U (-t) (p.piece x l t)) :
    GateRoute W φ m B J R N L V H T (p.node x i) (p.node x j) (j-i) := by
  rw [← neg_neg H,← neg_neg T,← hi,← hj]
  exact ⟨fun h => h.run_forward hab hf (fun l h₁ h₂ t ht => (hs l h₁ h₂ t ht).safe),
    fun h => h.run_backward hab hf hs⟩

theorem join (a : GateRoute W φ m B J R N L V H M x z i)
    (b : GateRoute W φ m B J R N L V M T z w j) :
    GateRoute W φ m B J R N L V H T x w (i+j) := by
  have h₀ (r : Rules) (ζ : ℝ) (h : GateRules W φ m B J R N L ζ 1 V r) :
      0 ≤ V*(N+1) := mul_nonneg h.nonneg (by linarith only [(h.have_gauges N le_rfl).some.pos])
  constructor
  · intro r ζ E h hh he
    rw [Nat.cast_add,add_comm (i:ℝ),add_mul,add_assoc] at he ⊢
    exact b.up h (a.up h hh ((le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg j) (h₀ r ζ h))).trans he)) he
  intro r ζ E h hh he
  rw [Nat.cast_add,add_mul,add_assoc] at he ⊢
  exact a.down h (b.down h hh ((le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg i) (h₀ r ζ h))).trans he)) he

end GateRoute

theorem GateSight.route (o : GateSight W φ m B J R K r)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : U ≤ 2*K)
    (hab : i ≤ j) (hj : j ≤ p.n) (hi : p.time i = -H) (ht : p.time j = -T)
    (hspeed : cost r K ≤ V) (hm : N ≤ T) (hM : N ≤ (4/3)*K)
    (hu : H ≤ L) (hH : L ≤ 2*N)
    (hfix : N ≤ K ∨ ∃ b : ℕ, N = b)
    (hs : ∀ l < p.n, ∀ t ∈ p.arc l, GateState W φ m B J R U (-t) (p.piece x l t)) :
    GateRoute W φ m B J R N L V H T (p.node x i) (p.node x j) (j-i) := by
  refine GateRoute.portion hab hi ht ?_ (fun _ _ h => hs _ (h.trans_le hj))
  intro l hl' hj'
  apply o.arc hf hb hl (hj'.trans_le hj) hspeed _ hM _ hH hfix
  · exact hm.trans (by rw [← neg_neg T,← ht]; exact neg_le_neg (p.order hj'))
  · exact le_trans (neg_le_neg (p.order hl')) (by rw [hi,neg_neg];exact hu)

end Critical.Shield.Method.Vary
