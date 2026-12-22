import PaperAlignment.PrefixRange
import PaperAlignment.PrefixBand

/-! A bound for the actual intervening correction, including the last one. -/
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
variable {σ : ℝ}

theorem pulse_thermal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m},
      a.Origin W φ L B → a.i.length = n → ∀ i < a.r.k, priorSafe a P (i+1) →
      let w := Real.exp (a.r.logPoint (i+1))
      ∀ {t : ℝ} (ht : 0 < t), σ*w^2 ≤ t → t ≤ w^2/4 →
      ∀ p : ℕ, 0 < p → Arc.Entries (supply P) p ht w (pulseField a i) (C*((1+p)/n)) := by
  obtain ⟨_,_,_,_,hp⟩ := post_supply W φ m L B hm
  obtain ⟨_,_,hi⟩ := incoming_slots q
  obtain ⟨C,hC,h⟩ := jump_thermal hσ q
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,hi,h] with n hp' hi' h'
  intro a ho ha i hj hs w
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
  unfold w
  rw [he,he']
  intro t ht hlo hup n' hn'
  refine Arc.entries_quadratic (Real.exp_pos _) (delta_meas ho p) ?_
    (h' (v := b) ho ha (hs i (Nat.lt_succ_self i)).safe (hi' (v := b) ho ha).2 p ht hlo hup) hn'
  intro z f
  have hr (f : UnitTorusL2) :
      unitTorusL2Conjugation (Source.incoming b z f) = incoming b z (unitTorusL2Conjugation f) :=
    field_real (full b) ho (le_refl i) (at_decision b) z f
  simp only [deltaField,ContinuousLinearMap.sub_apply,map_sub,hr]
  exact congrArg (fun u => u - Source.incoming b z (unitTorusL2Conjugation f)) (p.real ho z f)

end PointCut
end Critical.Shield.Method
