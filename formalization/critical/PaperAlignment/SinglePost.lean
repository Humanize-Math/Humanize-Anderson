import Critical.JointCellOrigin
import Critical.AlarmTiltRead
import Critical.ShortProbeSurvey
import Critical.JointPointKernel

/-! Part II, §19. Transfer the endpoint estimates across the last jump.
The decision just before the stopping radius is included. -/
noncomputable section
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance singlePointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance singlePointSpace : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force
variable {i : ℕ} {l D A K : ℝ}

theorem pulse_entries_closed (ho : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hi : i < a.r.k) (p : Post a i (a.r.logPoint (i+1))) (hn : 1 ≤ a.i.length)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hV : Entry (supply P) (courseField a i (a.r.logPoint (i+1))) (a.r.logPoint (i+1))
      a.i.length A)
    (hU : PointPrice (supply P) (pulseField a i) (Real.exp (a.r.logPoint (i+1))) a.i.length D 8)
    (hT : ∀ p, Arc.Entries (supply P) p (peeling (a.r.logPoint (i+1)))
      (Real.exp (a.r.logPoint (i+1))) (courseField a (i+1) (a.r.logPoint (i+1))) K) :
    Entry (supply P) (courseField a (i+1) (a.r.logPoint (i+1))) (a.r.logPoint (i+1))
      a.i.length (4*(A+D)+K) := by
  have h₀ := (ho.control_stationary hmv hi (a.r.arc_left (i+1))).1.meas
  have h₁ := (ho.control_stationary hmv (Nat.le_of_succ_le hi) (a.r.arc_right i)).1.meas
  refine Entry.combine (U := pulseField a i) hn hA hD hK (fun f => (h₀ f).sub (h₁ f)) h₀ ?_ ?_ hV hU hT
  · intro z f
    simp only [pulseField,ContinuousLinearMap.sub_apply,map_sub,p.real ho.origin z f,
      ho.preserves hi (a.r.arc_right i) z f]
  · intro z
    unfold pulseField
    abel

variable {H : ℝ}

theorem post_entries (h : Tilt.Data W φ m L B J A rates e H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m},
      a.i.length = n → a.i.length = a.N → Half.Domain W φ m L B J A a →
      let X := a.r.logPoint a.r.k
      Entry (supply P) (courseField a a.r.k X) X n C := by
  let e' : TailRange := ⟨e.f,min e.z 1,e.c,e.strength,lt_min e.top zero_lt_one,e.rate⟩
  obtain ⟨g⟩ := h.bounds.family
  obtain ⟨K₀,C,hK,hC,hp⟩ := prior_entries W φ m L B J e' (min_le_right _ _)
  obtain ⟨D,hD,hd⟩ := pulse_price W φ m (L+1) B g.profiles
  obtain ⟨U,hU,hu⟩ := uniform_entries W φ m L B J
  obtain ⟨_,_,_,_,hs⟩ := post_supply W φ m (L+1) B g.profiles
  have he := Half.range h.peel h.seeds h.close h.high
  refine ⟨4*(C+D)+U,by positivity,?_⟩
  filter_upwards [hp,hd,hu,hs,h.last,he.estimates K₀ hK,eventually_ge_atTop (1:ℝ),
    (tendsto_roughThreshold_atTop_zero e'.f 4).eventually (ge_mem_nhds e'.top)]
    with n hp' hd' hu' hs' hl he' hn hz
  intro a ha hN hh X
  subst n
  have ho := hh.admissible hN h.close
  have hprior := (hl rfl hh).1
  let i := a.r.k - 1
  have hi : i+1 = a.r.k := Nat.sub_add_cancel ho.steps
  have hi' : i < a.r.k := hi.le
  have hi₀ : priorSafe a P i := fun j hj => hprior j (hj.trans hi')
  have hi₁ : priorSafe a P (i+1) := hi.symm ▸ hprior
  have hh' := (he' a rfl hh i hi' hi₀ _ (a.r.arc_right i)).2
  have hv := hp' rfl ho hz hi' hi₀ (a.r.arc_right i) le_rfl
    (fun z hz => hh' z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩)
  have heq : radiusTime (a.r.logPoint (i+1)) = a.r.t (i+1) := by
    have hu := a.r.logPoint_time (i+1)
    rw [min_eq_left hi.le,RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  obtain ⟨p⟩ := (hs' ho.origin rfl i hi' heq).1
  have ht := pulse_entries_closed ho g.moving hi' p hn hC.le hD hU.le hv
    (hd' ho.origin rfl i hi' hi₁ 8) (hu' rfl ho hi' (a.r.arc_left (i+1)))
  rw [hi] at ht
  exact ht

end PointCut
end Critical.Shield.Method
