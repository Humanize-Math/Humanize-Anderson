import PaperAlignment.EarlierSplitOperator
import PaperAlignment.EarlierSplitHermitian

/-! Complexification of the separated functional on Hermitian rows. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3200
set_option Elab.async false

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
local notation "L₂" => Lp ℂ 2 μ


variable [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace (S × S)]
local notation "πμ" => μ.prod μ

theorem bounded_kernel (U : E →ₗ[ℝ] (S × S → ℂ)) {p : E → ℝ} (hp : Cost p)
    (L : E →ₗ[ℝ] ℂ) (h : ∀ x, Continuous (U x))
    (hL : ∀ x, ‖L x‖ ≤ (∫ u, ‖U x u‖ ∂πμ) + p x) :
    ∃ b : S × S → ℂ, Integrable b πμ ∧ (∀ u, ‖b u‖ ≤ 2) ∧
      ∀ x, Hermitian (U x) → ‖L x - (∫ u, b u*U x u ∂πμ)‖ ≤ 2*p x := by
  obtain ⟨b,hb,hb',he⟩ := scalar_kernel U hp (Complex.reCLM.toLinearMap.comp L) h
    (fun x => (Complex.re_le_norm _).trans (hL x))
  obtain ⟨a,ha,ha',hf⟩ := scalar_kernel U hp (Complex.imCLM.toLinearMap.comp L) h
    (fun x => (Complex.im_le_norm _).trans (hL x))
  let K := fun u => symmetry b u + Complex.I * symmetry a u
  have hb₁ := symmetry_integrable hb
  have ha₁ := symmetry_integrable ha
  have ha₂ : Integrable (fun u => Complex.I * symmetry a u) πμ := ha₁.const_mul _
  have hb₂ := symmetry_bound hb'
  have ha₃ (u : S × S) : ‖Complex.I * symmetry a u‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_I,one_mul]; exact symmetry_bound ha' _
  refine ⟨K,hb₁.add ha₂,?_,?_⟩
  · intro u
    exact (norm_add_le _ _).trans ((add_le_add (hb₂ u) (ha₃ u)).trans_eq (by norm_num))
  intro x hx
  have hi : Integrable (U x) πμ :=
    (h x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he' : |(L x).re - (∫ u, ⟪b u,U x u⟫_ℝ ∂πμ)| ≤ p x := he x
  have hf' : |(L x).im - (∫ u, ⟪a u,U x u⟫_ℝ ∂πμ)| ≤ p x := hf x
  have hK : (∫ u, K u*U x u ∂πμ) = Complex.ofReal (∫ u, ⟪b u,U x u⟫_ℝ ∂πμ) +
      Complex.I * Complex.ofReal (∫ u, ⟪a u,U x u⟫_ℝ ∂πμ) := by
    unfold K
    simp_rw [add_mul]
    rw [integral_add (hi.bdd_mul hb₁.1 ⟨1,hb₂⟩) (hi.bdd_mul ha₂.1 ⟨1,ha₃⟩)]
    simp_rw [mul_assoc]
    rw [integral_const_mul, symmetry_exact hb hb' hi hx,symmetry_exact ha ha' hi hx]
  rw [hK,two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simpa only [Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_mul_re,Complex.I_mul_im,neg_zero,add_zero,zero_add] using add_le_add he' hf'

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
