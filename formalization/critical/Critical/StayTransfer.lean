import Critical.StayPrefix
import Critical.StayAux

/-! Uniform comparison of the two scalar tests at the reached radius. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Readout RealAxis
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [MeasurableSpace Ω]

theorem dual_eq (B : RealAxis.Hamiltonian) (P : Op) (η σ : ℝ) :
    dual B P η σ = B + ((-(Complex.I*(η:ℂ))) • (P*P) +
      (-(Complex.I*(σ:ℂ))) • (1:Op)).toLinearMap.comp UnitTorusDomain.subtype := by
  apply LinearMap.ext
  intro u
  change B u - (Complex.I*(η:ℂ)) • (P*P) u - (Complex.I*(σ:ℂ)) • (u:UnitTorusL2) =
    B u + ((-(Complex.I*(η:ℂ))) • (P*P) u + (-(Complex.I*(σ:ℂ))) • (u:UnitTorusL2))
  rw [neg_smul,neg_smul,sub_eq_add_neg,sub_eq_add_neg,add_assoc]

theorem dual_measurable (b : Modes.Sample Ω) (P : Op) (η σ : ℝ) {A : Ω → Op}
    (hi : ∀ x, IsDomainInverse (dual (b.A x) P η σ) (A x)) : Measurable A := by
  apply b.inverse_measurable ((-(Complex.I*(η:ℂ))) • (P*P) + (-(Complex.I*(σ:ℂ))) • (1:Op))
  intro x
  rw [← dual_eq]
  exact hi x

namespace Contact
variable {δ : ℝ} (y : Contact Ω δ)

def A (η σ : ℝ) (x : Ω) : Op := resolved (dual (y.b.A x) y.P η σ)

def entry (η σ : ℝ) (f : UnitTorusL2) (x : Ω) := ⟪f,y.A η σ x f⟫_ℂ

variable {η σ : ℝ} (hη : 0 < η) (hσ : 0 ≤ σ) (hs : y.S*η ≤ 1)
    (ht : σ*(contactBound δ/η) ≤ 1/2)

include hη hσ hs ht in
theorem A_spec (x : Ω) : IsDomainInverse (dual (y.b.A x) y.P η σ) (y.A η σ x) := by
  obtain ⟨X,hx,hX⟩ := y.heat hη hs x
  obtain ⟨Y,hy,-⟩ := small_shift (B := dual (y.b.A x) y.P η σ)
    (a := Complex.I*(σ:ℂ)) hx (fun _ => rfl) hX
      (by rw [HeatData.norm_shift hσ]; exact ht)
  have he : ∃ U, IsDomainInverse (dual (y.b.A x) y.P η σ) U := ⟨Y,hy⟩
  rw [A,resolved,dif_pos he]
  exact he.choose_spec

include hη hσ hs ht in
theorem transfer (Q : ProbabilityMeasure Ω) {f : UnitTorusL2} (hf : RealProbe f) :
    |M Q (y.entry η σ f) - M Q (contactEntry y.d η f)| ≤
      liftLoss f (contactBound δ) y.S η σ := by
  have ha := y.A_spec hη hσ hs ht
  have hm := dual_measurable y.b y.P η σ ha
  have hc : Continuous (fun v : UnitTorusL2 => ⟪f,v⟫_ℂ) := continuous_const.inner continuous_id
  refine score_integral (hc.measurable.comp
    (hm.apply_continuousLinearMap f)).aemeasurable (contactMeasurable y.d η f).aemeasurable
    ?pos (.of_forall (contact_nonneg y.d hη f)) ?_
  case pos =>
    exact .of_forall fun x => by
      rw [entry,dual_im (ha x) (y.realB x) (half_symm y.a y.s) f]
      positivity
  · exact .of_forall fun x => by
      obtain ⟨X,hx,hX⟩ := y.heat hη hs x
      exact dual_entry (y.data x) rfl hη hσ (contactBound_pos y.pos).le hx
        (y.d.atDamping_spec _ hη x) (ha x) hX (y.d.atDamping_norm _ hη x) ht hf


end Contact
end Critical.Trajectory.FirstContact
