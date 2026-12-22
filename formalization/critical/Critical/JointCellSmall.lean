import Critical.JointCellFlow
import Critical.JointCellJump
import Critical.JointCellInduction

/-! The three small-height charges are paid on the same family
of cuts, with no input for the current small-height tail. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


theorem small_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ rates : Contact.Rates, SmallFrom W φ m L B J rates e d K₀ := by
  obtain ⟨K₀,h₀,h⟩ := flow_cost W φ m L B J e hm hmv hl hb he hd
  refine ⟨K₀,h₀,?_⟩
  intro rates K hK hk
  obtain ⟨u,hu,h₁⟩ := initial_cost W φ m J hl hb hm hmv hd e.strength hK.le
  obtain ⟨v,hv,h₂⟩ := h K hk
  obtain ⟨w,hw,h₃⟩ := jump_cost W φ m J hl hb hm hmv hd e.strength hK.le
  refine ⟨min u (min v w),by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃] with N h₁' h₂' h₃'
  intro a ha ho _ _ j hj x hx _ hs past _ s z hz hsmall y t ht
  subst N
  obtain ⟨hu',he'⟩ := le_min_iff.mp hsmall
  obtain ⟨hmin,hmax⟩ := le_min_iff.mp hu'
  obtain ⟨hv',hw'⟩ := le_min_iff.mp hmax
  exact ⟨h₁' rfl ho hx s hz hmin (he'.trans he) y t ht,
    h₂' rfl ho hj hs past hx s hz hv' he' y t ht,
    h₃' rfl ho hj hs hx s hz hw' (he'.trans he) y t ht⟩

end PointCut
end Critical.Shield.Method
