import Critical.ContactStationaryAnchor

/-! A fourth moment at one slot bounds the four products appearing in
the connected correlation. No independence within a product ia used. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory
open scoped FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {F : Ω → Edge → ℂ}
  {a : ℝ} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

local notation "μ" => (Q : Measure Ω)

structure FourthAt (Q : ProbabilityMeasure Ω) (F : Ω → Edge → ℂ) (a : ℝ) : Prop where
  integrable : ∀ p, Integrable (fun x => ‖F x p‖^4) (Q : Measure Ω)
  bound : ∀ p, (∫ x, ‖F x p‖^4 ∂(Q : Measure Ω)) ≤ a^4

variable (h : FourthAt Q F a)
include h

theorem FourthAt.push {s : Y → Ω} (hs : MeasurePreserving s ν μ) (p : Edge) :
    Integrable (fun y => ‖F (s y) p‖^4) ν ∧
    (∫ y, ‖F (s y) p‖^4 ∂ν) ≤ a^4 := by
  have hi : Integrable (fun x => ‖F x p‖^4) (ν.map s) := by rw [hs.map_eq]; exact h.integrable p
  refine ⟨(integrable_map_measure hi.1 hs.measurable.aemeasurable).mp hi,?_⟩
  have he := integral_map hs.measurable.aemeasurable (show
    AEStronglyMeasurable (fun x => ‖F x p‖^4) (ν.map s) by rw [hs.map_eq]; exact (h.integrable p).1)
  rw [hs.map_eq] at he
  exact he.symm.trans_le (h.bound p)

theorem FourthAt.product {s t u v : Y → Ω}
    (hs : MeasurePreserving s ν μ) (ht : MeasurePreserving t ν μ)
    (hu : MeasurePreserving u ν μ) (hv : MeasurePreserving v ν μ) (z : Four) :
    ‖∫ y, four (F (s y)) (F (t y)) (F (u y)) (F (v y)) z ∂ν‖ ≤ a^4 := by
  obtain ⟨ia,bs⟩ := h.push hs z.1.1
  obtain ⟨it,bt⟩ := h.push ht z.1.2
  obtain ⟨iu,bu⟩ := h.push hu z.2.1
  obtain ⟨iv,bv⟩ := h.push hv z.2.2
  refine (norm_integral_le_of_norm_le (((ia.add it).add (iu.add iv)).div_const 4)
    (.of_forall fun y => ?_)).trans ?_
  · simp only [four,norm_mul,Complex.norm_conj,Pi.add_apply,Pi.div_apply]
    have he (r s t u : ℝ) : r*s*(t*u) ≤ (r^4+s^4+(t^4+u^4))/4 := by
      nlinarith only [sq_nonneg (r*s-t*u),sq_nonneg (r^2-s^2),sq_nonneg (t^2-u^2)]
    exact he _ _ _ _
  · rw [integral_div,integral_add' (ia.add it) (iu.add iv),integral_add' ia it,integral_add' iu iv]
    linarith only [bs,bt,bu,bv]

theorem FourthAt.truncated_bound (z : Four) : ‖truncated Q F z‖ ≤ 4*a^4 := by
  have hi : MeasurePreserving id μ μ := MeasurePreserving.id _
  have hl : MeasurePreserving Prod.fst ((μ).prod μ) μ := ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hr : MeasurePreserving Prod.snd ((μ).prod μ) μ := ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (h.product hi hi hi hi z) (h.product hl hl hr hr z)))
      (h.product hl hr hl hr z))) (h.product hl hr hr hl z)).trans_eq ?_)
  ring

end Critical.Stay.Source.EndpointKernel
