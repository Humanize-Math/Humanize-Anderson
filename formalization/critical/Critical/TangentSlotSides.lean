import Critical.TangentSlotPivot
import Critical.TangentSlotJet
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotSidesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm



open Rings

variable {E P : ℝ} {x y : UnitTorus} {z z' : Z} {f g : H}

def slotOutput (z : Z) (v : State) (T : Op) (f g : H) :=
  ⟪a.G z f,markedLeg a z v T g⟫_ℂ

structure SlotSide (z : Z) (f : H) (x : UnitTorus) (r P E : ℝ) : Prop where
  bounded : ‖f‖ ≤ P
  main : ‖a.G z f‖ ≤ P
  graph : 2*‖torusFreeGenerator 1 (lift a z f)‖ ≤ P
  tail : ∃ u : UnitTorusDomain, Alarm.Inside (u:H) x r ∧ ‖a.G z f-(u:H)‖ ≤ E

variable {a}

theorem slot_far (v : State) (T : Op) (hr : 0 < r) (hu : 9*(256*r) ≤ 1)
    (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1)
    (hf : SlotSide a z f x r P E) (hg : SlotSide a z g y r P E)
    (hd : 32769*r < dist x y)
    (hT : ∀ u v : UnitTorusDomain, Alarm.Inside (u:H) x r →
      Alarm.Inside (v:H) y r → ⟪(u:H),T (v:H)⟫_ℂ = 0) :
    ‖slotOutput a z v T f g‖ ≤
      16*ringCost r P E*((1+‖kinetic v‖)+‖T‖) := by
  obtain ⟨u,hu',hv'⟩ := hf.tail
  obtain ⟨w,hw',hw⟩ := hg.tail
  have hh : ‖⟪a.G z f,kineticJet v (lift a z g)⟫_ℂ‖ ≤ 16*(1+‖kinetic v‖)*ringCost r P E := by
    rw [← inner_conj_symm, RCLike.norm_conj]
    exact far_jet (u:=lift a z g) (v:=lift a z f) (f:=(w:H)) (g:=(u:H)) v hr hu hp he hg.main hg.graph hf.graph hw' hu' hw hv'
      (by rw [dist_comm]; exact hd)
  have h₁ := pivot_pair T (zero_le_one.trans hp) hE (he.trans hp)
    hf.main hg.main hv' hw (hT u w hu' hw')
  have hn := zero_le_one.trans hp
  have h₂ : 3*P*E ≤ 16*ringCost r P E := by
    unfold ringCost
    linarith only [mul_nonneg hn hE,show 0 ≤ (24*ringGain^2/r^2+1)*P^2*Real.sqrt E by positivity]
  change ‖⟪a.G z f,kineticJet v (lift a z g) + T (a.G z g)⟫_ℂ‖ ≤ _
  rw [inner_add_right]
  exact (norm_add_le _ _).trans ((add_le_add hh
    (h₁.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))).trans_eq (by ring))

theorem slot_near (v : State) (T U : Op) (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1)
    (hf : SlotSide a z f x r P E) (hg : SlotSide a z g y r P E)
    (ha : ‖a.b.V z‖ ≤ P) (hb : ‖a.b.V z'‖ ≤ P) (hG : ‖a.G z'‖ ≤ P)
    (ht : a.S⁻¹ ≤ P)
    (hV : ∀ u : UnitTorusDomain, Alarm.Inside (u:H) x r ∨ Alarm.Inside (u:H) y r →
      a.b.V z' (u:H) = a.b.V z (u:H))
    (hT : ∀ u w : UnitTorusDomain, Alarm.Inside (u:H) x r →
      Alarm.Inside (w:H) y r → ⟪(u:H),U (w:H)⟫_ℂ = ⟪(u:H),T (w:H)⟫_ℂ) :
    ‖slotOutput a z' v U f g-slotOutput a z v T f g‖ ≤
      99*P^11*E*(‖kinetic v‖ + (‖U‖+‖T‖)) := by
  obtain ⟨u,hu',hv'⟩ := hf.tail
  obtain ⟨w,hw',hw⟩ := hg.tail
  let L := ‖kinetic v‖ + (‖U‖+‖T‖)
  have hL : 0 ≤ L := by unfold L; positivity
  have hn := zero_le_one.trans hp
  have hv := pivot_side _ _ hb ha hv' (hV u (.inl hu'))
  have hx := pivot_side _ _ hb ha hw (hV w (.inr hw'))
  have hm : ‖markedLeg a z' v U‖ ≤ 24*P^8*L := (marked_price a z' v U hp hG
    (hb.trans (le_self_pow₀ hp (by decide))) (ht.trans (le_self_pow₀ hp (by decide)))).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _)))
        (by positivity))
  have h₁ : ‖⟪a.G z f,(U-T) (a.G z g)⟫_ℂ‖ ≤ 3*P*E*L := by
    refine (pivot_pair (U-T) hn hE (he.trans hp) hf.main hg.main hv' hw ?_).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (le_add_of_nonneg_left (norm_nonneg _))) (by positivity))
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,hT u w hu' hw',sub_self]
  refine (pivot_difference a z z' v T U f g hn hG hf.main hg.bounded hv hx).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hn)
    (by positivity)) (add_le_add h₁ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (by positivity)) hn))).trans ?_
  change _ ≤ 99*P^11*E*L
  rw [show P*(2*P*E)*(24*P^8*L*P) + (3*P*E*L+P*(24*P^8*L*(2*P*E))) =
    (48*P^11+3*P+48*P^10)*E*L by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
    linarith only [le_self_pow₀ hp (n:=11) (by decide),
      pow_le_pow_right₀ hp (by decide : 10 ≤ 11)]) hE) hL

end Critical.Shield.Method.Vary.Gauge.Shot
