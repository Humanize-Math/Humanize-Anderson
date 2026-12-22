import Critical.JointCellJumpPrice
import Critical.JointCellTape
import Critical.ContactEighthVisit

/-! Estimates of the actual jump at every mesh interface. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

open Scan Force
variable {i : ℕ}

def pulseField (a : Course (Space Ω) m) (i : ℕ) (z : Space Ω) : UnitTorusOperator :=
  courseField a (i+1) (a.r.logPoint (i+1)) z - courseField a i (a.r.logPoint (i+1)) z

theorem pulse_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m},
      a.Origin W φ L B → a.i.length = n → ∀ i < a.r.k, priorSafe a P (i+1) →
      ∀ k, PointPrice (supply P) (pulseField a i) (Real.exp (a.r.logPoint (i+1))) n C k := by
  obtain ⟨_,_,_,_,hp⟩ := post_supply W φ m L B hm
  obtain ⟨_,_,hi⟩ := incoming_slots q
  obtain ⟨C,hC,h⟩ := jump_price q
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,hi,h] with n hp' hi' h'
  intro a ho ha i hj hs k
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,i,hj,(a.r.tiles i).label 0,fun j h => (hs j (h.trans (Nat.lt_succ_self _))).safe⟩
  have he : a.r.logPoint (i+1) = Source.decision b := by
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  obtain ⟨⟨p⟩,_⟩ := hp' ho ha i hj (decision_time b)
  have he' : pulseField a i = deltaField b := by
    unfold pulseField
    rw [he,show courseField a i (Source.decision b) = incoming b from
      track_field (full b) ho (le_refl i) (at_decision b)]
    rfl
  rw [he,he']
  intro t ht
  exact h' (v := b) ho ha (hs i (Nat.lt_succ_self i)).safe (hi' (v := b) ho ha).2 p k ht

theorem pulse_tape (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m},
      a.Origin W φ L B → a.i.length = n → ∀ i, i+1 < a.r.k → priorSafe a P (i+1) →
      let w := Real.exp (a.r.logPoint (i+1))
      ∀ {t : ℝ} (ht : 0 < t), t = w^2/8 →
      HasTape W φ m a (i+1) w H γ (Source.raw ht ∘ pulseField a i) := by
  obtain ⟨H,γ,N,hH,hγ,h⟩ := Scan.tape_changes (L := L) (B := B) W φ m hm
  refine ⟨H,γ,hH,hγ,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro a ho ha i hj hs w t ht he
  subst t
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,i+1,hj,(a.r.tiles (i+1)).label 0,fun j h => (hs j h).safe⟩
  let r := full b
  have hi : i < r.k := Nat.lt_succ_self _
  have hx : a.r.logPoint (i+1) = r.logRadius (i+1) := by
    rw [Mesh.logPoint,min_eq_left hj.le]
    rfl
  have h₀ : courseField a i (a.r.logPoint (i+1)) = r.field i (r.logRadius (i+1)) := by
    rw [hx,track_field r ho hi.le (r.incoming hi)]
  have h₁ : courseField a (i+1) (a.r.logPoint (i+1)) = r.field (i+1) (r.logRadius (i+1)) := by
    rw [hx,track_field r ho hi (r.outgoing hi)]
  have heq : Source.raw ht ∘ pulseField a i = changeAt r i := by
    funext z
    ext ⟨u,v⟩
    simp only [Function.comp_apply,Scan.changeAt,ContinuousMap.sub_apply,Source.raw,ContinuousMap.coe_mk,
      pulseField,h₀,h₁,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right,
      Complex.sub_re]
    unfold w
    simp only [hx]
  rw [heq,show w = crossRadius b.p.r i from (congrArg Real.exp hx).trans (jump_radius r hi)]
  exact h ho (by rw [ha]; exact hn) r i hi

end PointCut
end Critical.Shield.Method
