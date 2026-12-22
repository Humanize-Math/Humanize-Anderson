import PaperAlignment.WaveAverageFourth
import PaperAlignment.WaveAveragePhase

/-! Average all spatial endpoints by the same Haar translation. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact.Contact
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {V : Ω → Edge → ℂ} {n : ℕ}
local notation "μ₀" => (Q : Measure Ω)

local instance addPair {X : Type*} [MeasurableSpace X] [Add X] [MeasurableAdd X] :
    MeasurableAdd (X × X) :=
  ⟨fun z => (measurable_fst.const_add z.1).prodMk (measurable_snd.const_add z.2),
    fun z => (measurable_fst.add_const z.1).prodMk (measurable_snd.add_const z.2)⟩
local instance : endpointVolume.IsAddLeftInvariant := by
  unfold endpointVolume
  exact Measure.prod.instIsAddLeftInvariant
local instance : (endpointVolume.prod endpointVolume).IsAddLeftInvariant := by
  exact Measure.prod.instIsAddLeftInvariant

theorem averaging {ι : Type*} [MeasurableSpace ι] [AddCommGroup ι] [MeasurableAdd ι]
    {ν : Measure ι} [IsFiniteMeasure ν] [ν.IsAddLeftInvariant]
    {G f : ι → ℂ} {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    (hi : Integrable G ν) (g : UnitTorus → ι)
    (ht : ∀ z x, G (g z + x) = G x)
    (hm : Measurable (fun w : UnitTorus × ι => f (g w.1 + w.2))) :
    (∫ x, f x * G x ∂ν) =
      ∫ x, (∫ z, f (g z + x)) * G x ∂ν := by
  have he (z : UnitTorus) : (∫ x, f x * G x ∂ν) =
      ∫ x, f (g z + x) * G x ∂ν := by
    rw [← integral_add_left_eq_self (μ := ν) (fun x => f x * G x) (g z)]
    simp_rw [ht]
  have hw : Integrable (Function.uncurry (fun z x => f (g z + x) * G x))
      ((volume : Measure UnitTorus).prod ν) := by
    have hh : Integrable (fun _ : UnitTorus => (1:ℂ)) := integrable_const _
    have h₀ : Integrable (fun w : UnitTorus × ι => G w.2)
        ((volume : Measure UnitTorus).prod ν) := by simpa only [one_mul] using hh.mul_prod hi
    exact weighted hm (fun w => hb _) h₀
  calc
    _ = ∫ _z : UnitTorus, ∫ x, f x * G x ∂ν := by simp
    _ = ∫ z : UnitTorus, ∫ x, f (g z + x) * G x ∂ν :=
      integral_congr_ae (.of_forall he)
    _ = _ := by rw [integral_integral_swap hw];simp_rw [integral_mul_const]

theorem average_covariance (hs : StationaryField Q V) (hr : Regular νₑ Q V)
    {f : Two → ℂ} (hf : Measurable f) {B : ℝ} (hb : ∀ p, ‖f p‖ ≤ B) :
    (∫ p, f p * cov Q V p ∂ρ₂) =
      ∫ p, (∫ z, f (moveTwo z p)) * cov Q V p ∂ρ₂ := by
  exact averaging hb hr.covariance.integral_prod_right
    (fun z => ((z,z),(z,z))) hs.covariance
    (hf.comp (by
      change Measurable (fun z : UnitTorus × Two => ((z.1+z.2.1.1,z.1+z.2.1.2),
        (z.1+z.2.2.1,z.1+z.2.2.2)))
      fun_prop))

theorem second_test (hr : Regular νₑ Q V) {X Y : Ω → ℝ} {a b : Edge → ℂ}
    (hX : Represents νₑ V X a) (hY : Represents νₑ V Y b)
    (ha : Continuous a) (hb : Continuous b) {B : ℝ} (hw : ∀ p, ‖two a b p‖ ≤ B) :
    Complex.ofReal (∫ ω, X ω * Y ω ∂μ₀) = ∫ z, two a b z * cov Q V z ∂ρ₂ := by
  have hm : Measurable (two a b) := (Complex.continuous_conj.measurable.comp
    (ha.measurable.comp measurable_fst)).mul (hb.measurable.comp measurable_snd)
  unfold cov
  rw [← integral_complex_ofReal,← swap hm hw hr.covariance]
  apply integral_congr_ae
  filter_upwards with ω
  rw [two_tensor,← hX ω,← hY ω,Complex.conj_ofReal,Complex.ofReal_mul]

end Kernel
end Critical.Waves
end
