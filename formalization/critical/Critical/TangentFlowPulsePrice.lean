import Critical.JointCellPulse
import Critical.TangentFlowPulseDiscount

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

theorem pulse_lower {α : ℝ} (hα : 0 < α) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m},
      a.Origin W φ L B → a.i.length = n → ∀ i < a.r.k, priorSafe a P (i+1) →
      ∀ k, LowerSlot (supply P) (pulseField a i) (Real.exp (a.r.logPoint (i+1))) n C α k := by
  obtain ⟨_,_,_,_,hp⟩ := post_supply W φ m L B hm
  obtain ⟨_,_,hi⟩ := incoming_slots q
  obtain ⟨C,hC,h⟩ := jump_below q hα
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

end PointCut
end Critical.Shield.Method

