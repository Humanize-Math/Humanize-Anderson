import Critical.ContactStationaryField

/-! An independent pair of copies can be shifted by the same
deterministic vector. This gives invariance of all three pair
contractions, including the crossed pairing. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory
open scoped FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {F : Ω → Edge → ℂ}
  (h : StationaryField Q F)
local notation "μ" => (Q : Measure Ω)

def moveTwo (z : UnitTorus) (p : Two) : Two := (move z p.1,move z p.2)
def moveFour (z : UnitTorus) (p : Four) : Four := (moveTwo z p.1,moveTwo z p.2)

private theorem push {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure X} {ν : Measure Y} {f : X → Y} {G : Y → ℂ}
    (hp : MeasurePreserving f π ν) (hg : Measurable G) :
    (∫ x, G x ∂ν) = ∫ y, G (f y) ∂π := by
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable

include h
theorem StationaryField.copies (z : UnitTorus) {G H : Ω × Ω → ℂ}
    (hg : Measurable G) (hh : Measurable H)
    (he : ∀ x y : Ω × Ω, (∀ p, F y.1 (move z p) = F x.1 p) →
      (∀ p, F y.2 (move z p) = F x.2 p) → G y = H x) :
    (∫ x, G x ∂(μ).prod μ) = ∫ x, H x ∂(μ).prod μ := by
  obtain ⟨π,hl,hr,ht⟩ := h.coupling z
  have pl : MeasurePreserving Prod.fst π μ := ⟨measurable_fst,hl⟩
  have pr : MeasurePreserving Prod.snd π μ := ⟨measurable_snd,hr⟩
  haveI : IsProbabilityMeasure π := ⟨by
    have hu := congrArg (fun m : Measure Ω => m Set.univ) hl
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,
      measure_univ] using hu⟩
  rw [push (pr.prod pr) hg,push (pl.prod pl) hh]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht] with x h₁ h₂
  exact he _ _ h₁ h₂

theorem StationaryField.covariance (z : UnitTorus) (p : Two) :
    cov Q F (moveTwo z p) = cov Q F p := by
  have hm (r : Two) : Measurable (fun x => two (F x) (F x) r) :=
    (Complex.continuous_conj.measurable.comp (h.measured _)).mul (h.measured _)
  exact h.observe z (hm _) (hm _) fun _ _ ht => by simp only [two,moveTwo,ht]

private theorem four_measured {X : Type*} [MeasurableSpace X] {a b c d : X → Ω}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (r : Four) : Measurable (fun x => four (F (a x)) (F (b x)) (F (c x)) (F (d x)) r) :=
  (Complex.continuous_conj.measurable.comp
    (((h.measured _).comp ha).mul ((h.measured _).comp hb))).mul
      (((h.measured _).comp hc).mul ((h.measured _).comp hd))

theorem StationaryField.connected (z : UnitTorus) (p : Four) :
    truncated Q F (moveFour z p) = truncated Q F p := by
  have h₀ (r : Four) : Measurable (fun x => diagonal F x r) :=
    four_measured h measurable_id measurable_id measurable_id measurable_id r
  have h₁ (r : Four) : Measurable (fun x => direct F x r) :=
    four_measured h measurable_fst measurable_fst measurable_snd measurable_snd r
  have h₂ (r : Four) : Measurable (fun x => parallel F x r) :=
    four_measured h measurable_fst measurable_snd measurable_fst measurable_snd r
  have h₃ (r : Four) : Measurable (fun x => reversePair F x r) :=
    four_measured h measurable_fst measurable_snd measurable_snd measurable_fst r
  unfold truncated
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (h.observe z (h₀ (moveFour z p)) (h₀ p) ?_) (h.copies z (h₁ (moveFour z p)) (h₁ p) ?_))
    (h.copies z (h₂ (moveFour z p)) (h₂ p) ?_)) (h.copies z (h₃ (moveFour z p)) (h₃ p) ?_)
  · intro x y he
    simp only [diagonal,four,moveFour,moveTwo,he]
  all_goals
    intro x y hu hv
    simp only [direct,parallel,reversePair,four,moveFour,moveTwo,hu,hv]

end Critical.Stay.Source.EndpointKernel
