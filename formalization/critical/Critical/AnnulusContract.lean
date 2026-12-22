import Critical.AnnulusResampleExterior

/-! Centering and conditional averaging contract the local square cost. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000


namespace Conditional

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem center_square {F : Ω → ℝ} (hi : Integrable F P)
    (hs : Integrable (fun z => F z^2) P) :
    let m := ∫ z, F z ∂P
    Integrable (fun z => (F z-m)^2) P ∧
      (∫ z, (F z-m)^2 ∂P) = (∫ z, F z^2 ∂P) - m^2 := by
  intro m
  have ha : Integrable (fun z => F z^2-2*m*F z) P := hs.sub (hi.const_mul (2*m))
  have he : (fun z => (F z-m)^2) = fun z => F z^2 - 2*m*F z + m^2 :=
    funext fun _ => by ring
  rw [he]
  refine ⟨ha.add (integrable_const _),?_⟩
  rw [integral_add ha (integrable_const _),integral_sub hs (hi.const_mul (2*m)),
    integral_const_mul,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change _ - 2*m*m + m^2 = _
  ring

theorem square_average {F : Ω × Ω → ℝ} (hf : Measurable F)
    (hs : Integrable (fun z => F z^2) (P.prod P)) :
    let X := fun z => ∫ w, F (z,w) ∂P
    Integrable X P ∧ Integrable (fun z => X z^2) P ∧
      (∫ z, X z^2 ∂P) ≤ (∫ z, F z^2 ∂P.prod P) := by
  intro X
  have hi := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hs).integrable
    (by norm_num)
  have he : ∀ᵐ z ∂P, X z^2 ≤ ∫ w, F (z,w)^2 ∂P := by
    filter_upwards [hi.prod_right_ae,hs.prod_right_ae] with z hz ht
    have hh := (center_square hz ht).2
    exact sub_nonneg.mp (hh ▸ (integral_nonneg (μ:=P) (fun w => sq_nonneg (F (z,w)-X z))))
  have hx : Integrable X P := hi.integral_prod_left
  have hu : Integrable (fun z => X z^2) P :=
    hs.integral_prod_left.mono' (hx.aestronglyMeasurable.pow 2)
      (he.mono fun _ hz => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
  exact ⟨hx,hu,(integral_mono_ae hu hs.integral_prod_left he).trans_eq (integral_prod _ hs).symm⟩

theorem recenter {F : Ω × Ω → ℝ} (hf : Measurable F)
    (hs : Integrable (fun z => F z^2) (P.prod P)) :
    let X := fun z => (∫ w, F (z,w) ∂P) - ∫ z, F z ∂P.prod P
    Integrable (fun z => X z^2) P ∧ (∫ z, X z ∂P) = 0 ∧
      (∫ z, X z^2 ∂P) ≤ (∫ z, F z^2 ∂P.prod P) := by
  have hi := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hs).integrable
    (by norm_num)
  obtain ⟨hx,hu,hh⟩ := square_average hf hs
  rw [integral_prod _ hi]
  obtain ⟨hc,he⟩ := center_square hx hu
  refine ⟨hc,?_,he.trans_le ((sub_le_self _ (sq_nonneg _)).trans hh)⟩
  rw [integral_sub hx (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,sub_self]

end Conditional
end Critical.Tangent.Cylindrical

