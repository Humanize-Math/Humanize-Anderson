import PaperAlignment.WaveAverageTensor

/-! Testing the connected kernel against two arbitrary real observables. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {ν : Measure Edge} [IsFiniteMeasure ν] {V : Ω → Edge → ℂ}
local notation "μ" => (Q : Measure Ω)
local notation "ρ" => Measure.prod (Measure.prod ν ν) (Measure.prod ν ν)

variable {X Y : Ω → ℝ} {a b : Edge → ℂ} {A B : ℝ}

def Represents (ν : Measure Edge) (V : Ω → Edge → ℂ) (X : Ω → ℝ)
    (a : Edge → ℂ) : Prop := ∀ ω, (X ω : ℂ) = ∫ z, a z * V ω z ∂ν

theorem fourth_test (hi : Regular ν Q V)
    (hx : (∫ ω, X ω ∂μ) = 0) (hy : (∫ ω, Y ω ∂μ) = 0)
    (hX : Represents ν V X a) (hY : Represents ν V Y b)
    (hm : Measurable a) (hn : Measurable b)
    (ha : ∀ z, ‖a z‖ ≤ A) (hb : ∀ z, ‖b z‖ ≤ B) :
    (fourthPair μ X Y : ℂ) = ∫ z, four a a b b z * truncated Q V z ∂ρ := by
  have hf : Measurable (four a a b b) := by
    exact (Complex.continuous_conj.measurable.comp
      ((hm.comp (measurable_fst.comp measurable_fst)).mul
      (hm.comp (measurable_snd.comp measurable_fst)))).mul
      ((hn.comp (measurable_fst.comp measurable_snd)).mul
      (hn.comp (measurable_snd.comp measurable_snd)))
  have hp : ∀ z, ‖four a a b b z‖ ≤ A^2*B^2 := by
    intro z
    simp only [four,norm_mul,Complex.norm_conj,sq]
    have hA := (norm_nonneg _).trans (ha z.1.1)
    have hB := (norm_nonneg _).trans (hb z.1.1)
    exact mul_le_mul (mul_le_mul (ha _) (ha _) (norm_nonneg _) hA)
      (mul_le_mul (hb _) (hb _) (norm_nonneg _) hB)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hA hA)
  have hx' (ω) := (hX ω).symm
  have hy' (ω) := (hY ω).symm
  rw [fourth_integral hi hf hp]
  simp only [Stay.Source.EndpointKernel.diagonal,direct,parallel,reversePair,
    four_tensor,hx',hy',map_mul,Complex.conj_ofReal,← Complex.ofReal_mul,
    integral_complex_ofReal,← Complex.ofReal_sub]
  have hxy : (∫ x, X x.1*X x.2*(Y x.1*Y x.2) ∂(μ).prod μ) =
      (∫ ω, X ω * Y ω ∂μ)^2 := by
    rw [sq,← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  have hyx : (∫ x, X x.1*X x.2*(Y x.2*Y x.1) ∂(μ).prod μ) =
      (∫ ω, X ω * Y ω ∂μ)^2 := by
    rw [sq,← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  rw [hxy,hyx,integral_prod_mul (fun x => X x * X x) (fun x => Y x * Y x)]
  simp only [fourthPair,hx,hy,sq]
  push_cast
  ring

end Kernel
end Critical.Waves
end
