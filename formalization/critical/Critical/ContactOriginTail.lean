import Critical.ContactStationaryField
import Critical.ContactRawPayment

/-! A deviation estimate is needed only at the origin of the
relative coordinate chart. No supremum over all centers appears in
the probability bound. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter ShortTest.ShortAt EndpointKernel
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {F : Ω → Edge → ℂ}
  {w g U a C : ℝ}

theorem tail_relative (h : StationaryField Q F) (z : UnitTorus) (p : Edge) (T : ℝ) :
    (Q : Measure Ω).real {ω | T < ‖F ω (move z p)‖} =
    (Q : Measure Ω).real {ω | T < ‖F ω p‖} := by
  obtain ⟨π,hl,hr,ht⟩ := h.coupling z
  have hm (r : Edge) : MeasurableSet {ω | T < ‖F ω r‖} :=
    measurableSet_lt measurable_const (h.measured _).norm
  unfold Measure.real
  congr 1
  refine Eq.trans (congrArg (fun μ : Measure Ω => μ {ω | T < ‖F ω (move z p)‖}) hr.symm) ?_
  dsimp only
  rw [Measure.map_apply measurable_snd (hm (move z p)),← hl,Measure.map_apply measurable_fst (hm p)]
  apply measure_congr
  filter_upwards [ht] with x hx
  change (T < ‖F x.2 (move z p)‖) = (T < ‖F x.1 p‖)
  rw [hx p]

structure OriginTail (Q : ProbabilityMeasure Ω)
    (F : Ω → Edge → ℂ) (w g U a C : ℝ) : Prop where
  cutoff : ∀ z p, ‖F z p‖ ≤ majorant w U p
  exceptional : ∀ y, (Q : Measure Ω).real
    {z | lossFactor g*g*majorant w U (0,y) < ‖F z (0,y)‖} ≤ C*Real.exp (-a*lossFactor g^2)

theorem OriginTail.deviations (ht : OriginTail Q F w g U a C) (h : StationaryField Q F) :
    Deviations Q F w g U a C := by
  refine ⟨ht.cutoff,?_⟩
  rintro ⟨x,y⟩
  have he : move x (0,y-x) = (x,y) := by simp [move,add_sub_cancel]
  have hm : majorant w U (x,y) = majorant w U (0,y-x) := by
    simp only [majorant,decay,dist_zero_right,dist_eq_norm,sub_zero]
  have hh := tail_relative h x (0,y-x) (lossFactor g*g*majorant w U (0,y-x))
  rw [he] at hh
  rw [hm,hh]
  exact ht.exceptional _

end Critical.Stay.Source
