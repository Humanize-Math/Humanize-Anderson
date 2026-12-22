import PaperAlignment.EarlierSplitDensity

/-! Linear map into L² from continuous observations. -/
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


variable [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S]
variable (U : E →ₗ[ℝ] (S → ℂ)) (h : ∀ x, Continuous (U x))

theorem square_integrable (x : E) (h : ∀ x, Continuous (U x)) : MemLp (U x) 2 μ :=
  (h x).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def operator (h : ∀ x, Continuous (U x)) (μ : Measure S) [IsProbabilityMeasure μ] : E →ₗ[ℝ] Lp ℂ 2 μ where
  toFun x := (square_integrable U (μ:=μ) x h).toLp _
  map_add' x y := by
    apply Lp.ext
    have hc (z : E) := (square_integrable U (μ:=μ) z h).coeFn_toLp
    filter_upwards [hc (x+y),hc x,hc y,
      Lp.coeFn_add ((square_integrable U (μ:=μ) x h).toLp _) ((square_integrable U (μ:=μ) y h).toLp _)]
      with u hz hx hy he
    rw [hz,he,Pi.add_apply,hx,hy,map_add,Pi.add_apply]
  map_smul' c x := by
    apply Lp.ext
    have hc (z : E) := (square_integrable U (μ:=μ) z h).coeFn_toLp
    filter_upwards [hc (c • x),hc x,
      Lp.coeFn_smul c ((square_integrable U (μ:=μ) x h).toLp _)] with u hz hx he
    simp only [RingHom.id_apply] 
    rw [hz,he,Pi.smul_apply,hx,map_smul,Pi.smul_apply]

theorem operator_ae (x : E) (h : ∀ x, Continuous (U x)) :
    ⇑(operator U h μ x) =ᵐ[μ] U x :=
  (square_integrable U (μ:=μ) x h).coeFn_toLp

theorem scalar_kernel {p : E → ℝ} (hp : Cost p) (L : E →ₗ[ℝ] ℝ)
    (h : ∀ x, Continuous (U x))
    (hL : ∀ x, L x ≤ (∫ u, ‖U x u‖ ∂μ) + p x) :
    ∃ b : S → ℂ, Integrable b μ ∧ (∀ u, ‖b u‖ ≤ 1) ∧
      ∀ x, |L x - (∫ u, ⟪b u,U x u⟫_ℝ ∂μ)| ≤ p x := by
  have hh (x : E) : mass (operator U h μ x) = ∫ u, ‖U x u‖ ∂μ := by
    unfold mass
    apply integral_congr_ae
    filter_upwards [operator_ae (μ:=μ) U x h] with z hz
    rw [hz]
  obtain ⟨b,hb,hb',he⟩ := real_kernel hp (operator U h μ) L (fun x => by rw [hh];exact hL x)
  refine ⟨b,hb,hb',fun x => ?_⟩
  have hI : (∫ u, ⟪b u,operator U h μ x u⟫_ℝ ∂μ) = ∫ u, ⟪b u,U x u⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [operator_ae (μ:=μ) U x h] with z hz
    rw [hz]
  rw [←hI];exact he x

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
