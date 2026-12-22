import Critical.AnnulusEvenScan
import Critical.AnnulusProjectScan

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass MeasureTheory ProbabilityTheory Set
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance freeReadoutCondFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

private theorem centered_condition {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → E} {F Y : Ω → ℝ}
    (hv : Measurable V) (hf : Integrable F μ) (hy : Integrable Y μ)
    (hm : AEStronglyMeasurable[MeasurableSpace.comap V inferInstance] Y μ)
    (he : ∀ {g : E → ℝ}, Measurable g → (∀ t, |g t| ≤ 1) →
      (∫ z, g (V z)*Y z ∂μ) = (∫ z, g (V z)*F z ∂μ) -
        (∫ z, g (V z) ∂μ)*(∫ z, F z ∂μ)) :
    Y =ᵐ[μ] fun z => (μ[F|MeasurableSpace.comap V inferInstance]) z - ∫ u, F u ∂μ := by
  let c := ∫ u, F u ∂μ
  have hc : (fun z => Y z+c) =ᵐ[μ] μ[F|MeasurableSpace.comap V inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hv.comap_le hf
      (fun _ _ _ => (hy.add (integrable_const c)).integrableOn) ?_
      (hm.add aestronglyMeasurable_const)
    intro A hA _
    obtain ⟨B,hB,rfl⟩ := hA
    have hh := he (g:=B.indicator (fun _ => 1)) (measurable_const.indicator hB)
      (fun t => by by_cases ht : t ∈ B <;> simp [ht])
    have h₀ (s : Ω → ℝ) :
        (fun z => B.indicator (fun _ => (1:ℝ)) (V z) * s z) =
          (V ⁻¹' B).indicator s := by
      funext z
      by_cases hz : V z ∈ B <;> simp [hz]
    have h₁ : (fun z => B.indicator (fun _ => (1:ℝ)) (V z)) =
        (V ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
      funext z
      by_cases hz : V z ∈ B <;> simp [hz]
    have hs := hv hB
    rw [h₀ Y,h₀ F,h₁,integral_indicator hs,integral_indicator hs,integral_indicator hs,
      setIntegral_const,smul_eq_mul,mul_one] at hh
    rw [integral_add hy.integrableOn (integrable_const c),hh,setIntegral_const,smul_eq_mul]
    exact sub_add_cancel _ _
  filter_upwards [hc] with z hz
  exact eq_sub_iff_add_eq.mpr hz

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel

local instance freeReadoutCondSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeReadoutCondBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ I : Type} [MeasurableSpace Γ] {A : ℝ}

namespace Scan

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (b : Scan Ω Γ I A) (a : Fin n → Channel)

theorem read_conditional (d : Stencil Γ I n A) (i : I) (t : Γ) :
    let V := Raw.localField W a (d.region i t)
    ((b.readings W a).motion W d).localY t i =ᵐ[ν₀]
      fun z => ((ν₀)[b.G i t|MeasurableSpace.comap V inferInstance]) z - ∫ u, b.G i t u ∂ν₀ := by
  intro V
  let v := b.readings W a
  have h₀ : Measurable V := (Raw.local_test W a (d.region i t)).measured
  have h₁ : Measurable[MeasurableSpace.comap V inferInstance] V := Measurable.of_comap_le le_rfl
  have hf : Measurable (b.G i t) := (b.measured i).comp (measurable_const.prodMk measurable_id)
  have he : Even.Bound ν₀ 1 (b.G i t) (Real.exp (10*A)) :=
    ⟨(Real.exp_pos _).le,hf.aestronglyMeasurable,
      eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using b.bound i t z) |>.trans_eq (by simp)⟩
  have hY := (b.conditional_even W a d i t one_ne_zero he).integral one_ne_zero
  have hF : Measurable (v.F W d i t) :=
    (v.measured_F W d i).comp (measurable_const.prodMk measurable_id)
  exact centered_condition h₀ (he.integral one_ne_zero) hY
    ((hF.comp h₁).aestronglyMeasurable.congr ((v.realize W d).local_test i t).symm)
    (fun hg hk => b.conditional_row W a d i t hg hk)

end Scan
end Raw
end Critical.Tangent.Cylindrical
