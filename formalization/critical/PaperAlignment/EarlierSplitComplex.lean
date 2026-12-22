import PaperAlignment.EarlierSplitBound

/-! One signed kernel, uniform for the full linear space of admissible perturbations. -/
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

def weighted (D : S × S → ℝ) (T : E →ₗ[ℝ] (S × S → ℂ)) : E →ₗ[ℝ] (S × S → ℂ) where
  toFun x u := D u * T x u
  map_add' x y := by ext1 u; simp only [map_add,Pi.add_apply,mul_add]
  map_smul' c x := by ext1 u; simp only [map_smul,Pi.smul_apply,RingHom.id_apply,mul_smul_comm]

theorem complex_kernel (T : E →ₗ[ℝ] (S × S → ℂ)) {p : E → ℝ} (hp : Cost p)
    (L : E →ₗ[ℝ] ℂ) (h : ∀ x, Continuous (T x))
    {D : S × S → ℝ} (hD : Continuous D) (hn : ∀ u, 0 ≤ D u) (hs : ∀ u, D u.swap = D u)
    (hL : ∀ x, ‖L x‖ ≤ (∫ u, D u * ‖T x u‖ ∂πμ) + p x) :
    ∃ b : S × S → ℂ, Integrable b πμ ∧ (∀ u, ‖b u‖ ≤ 2*D u) ∧
      ∀ x, Hermitian (T x) → ‖L x - (∫ u, b u*T x u ∂πμ)‖ ≤ 2*p x := by
  let U := weighted D T
  have he (x : E) (u : S × S) : U x u = (D u:ℂ)*T x u := rfl
  have hc : Continuous (fun u => (D u:ℂ)) := Complex.continuous_ofReal.comp hD
  have hU (x : E) : Continuous (U x) := hc.mul (h x)
  have he' (x : E) (u : S × S) : ‖U x u‖ = D u * ‖T x u‖ := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn u)]
  obtain ⟨b,hb,hb',hB⟩ := bounded_kernel U hp L hU
    (μ:=μ) (fun x => by simp_rw [he'];exact hL x)
  have hI : Integrable (fun u => (D u:ℂ)) πμ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun u => b u*D u,hI.bdd_mul hb.1 ⟨2,hb'⟩,?_,?_⟩
  · intro u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn u)]
    exact mul_le_mul_of_nonneg_right (hb' _) (hn _)
  intro x hx
  have hy : Hermitian (U x) := by
    intro u
    rw [he,he,hs,hx u,map_mul,Complex.conj_ofReal]
  simp_rw [mul_assoc]
  exact hB x hy

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
