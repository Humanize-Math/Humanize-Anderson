import Critical.ContactRawKernel
import Critical.DecayExpKernel

/-! Half-time identity for the two outer Fourier multipliers.
It represents the bridge by a difference of two exponentially
localized screening corrections. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Decay.MatrixLine
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

theorem half_correction {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    freeHeatSymbol (t/2) x / cutoffGreenSymbol t x =
      correctionSymbol (t/2) x - correctionSymbol t x := by
  have he : freeHeatSymbol t x = freeHeatSymbol (t/2) x * freeHeatSymbol (t/2) x := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  have hk : cutoffGreenSymbol t x = cutoffGreenSymbol (t/2) x *
      (1 + freeHeatSymbol (t/2) x) := by
    unfold cutoffGreenSymbol
    rw [he]
    ring
  apply (div_eq_iff (cutoffGreenSymbol_pos ht hx).ne').mpr
  rw [mul_comm, mul_sub,cutoffGreenSymbol_mul_correctionSymbol ht hx,hk,
    mul_right_comm,cutoffGreenSymbol_mul_correctionSymbol (half_pos ht) hx,he]
  ring

def bridgeKernel (G : KineticMatrix) (t : ℝ) (p : UnitTorus × UnitTorus) :=
  convolution G (t/2) p - convolution G t p

theorem bridge_continuous {G : KineticMatrix} (hG : matrixCube G (1/8))
    {t : ℝ} (ht : 0 < t) : Continuous (bridgeKernel G t) :=
  (continuous_convolution hG (half_pos ht)).sub (continuous_convolution hG ht)

theorem bridge_decay :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {G : KineticMatrix}, matrixCube G (1/8) →
      ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → ∀ x y : UnitTorus,
      ‖bridgeKernel G (w^2) (x,y)‖ ≤ (B / w^6)*Real.exp (-γ*(dist x y/w)) := by
  obtain ⟨B,γ,hB,hγ,h⟩ := exponential
  refine ⟨9*B,γ,by positivity,hγ,?_⟩
  intro G hG w hw hu hp x y
  let v := Real.sqrt (w^2/2)
  have hv : 0 < v := by unfold v; positivity
  have hs : v^2 = w^2/2 := Real.sq_sqrt (by positivity)
  have hl : v ≤ w := (sq_le_sq₀ hv.le hw.le).mp (by rw [hs]; linarith [sq_nonneg w])
  have he := h hG hv (hl.trans hu)
    ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*Real.pi)).trans hp) x y
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (div_le_div_of_nonneg_left (dist_nonneg : 0 ≤ dist x y) hv hl) (neg_nonpos.mpr hγ.le))
  have hk : v^6 = w^6/8 := by rw [show v^6 = (v^2)^3 by ring,hs]; ring
  rw [hs,hk] at he
  refine (norm_sub_le _ _).trans ((add_le_add (he.trans (mul_le_mul_of_nonneg_left hm
    (by positivity))) (h hG hw hu hp x y)).trans_eq ?_)
  ring

end Critical.Trajectory.FirstContact.Contact
