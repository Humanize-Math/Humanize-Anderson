import PaperAlignment.KineticMovingHeat
import PaperAlignment.KineticHeatFactor

/-! Transfer the heat multiplier in the moving domain. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingHeatRemainderUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}


variable {s : ℕ → ℝ} {σ : ℝ} {A : ℕ → KineticMatrix}


theorem terminal_limit
    (hw : Tendsto (fun n => (w n).L) atTop atTop)
    (hs : ∀ n, 0 < s n) (hp : 0 < σ) {γ : ℝ} (hγ : 0 < γ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hz : Tendsto s atTop (𝓝 0)) (v : H) :
    Tendsto (fun n => terminalSmoothing γ (s n) hγ.le (hs n) ((w n).view.adjoint v) -
      (w n).view.adjoint (rareEuclideanHeatAtTime (γ*σ) v)) atTop (𝓝 0) := by
  obtain ⟨_,he⟩ := heat_tracking w hw hs hp hγ ht hz
  have hh : Tendsto (fun n => Real.exp (γ*s n)) atTop (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero] using (Real.continuous_exp.tendsto _).comp (hz.const_mul γ)
  have hl := scale_lift w (he v) hh
  refine hl.congr' (.of_forall fun n => ?_)
  rw [heat_identity (w n) (hs n) hγ,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem remainder_norm {s α : ℝ} (hg : matrixCube G (1/8)) (hs : 0 < s)
    (ha : α ≤ 1/4) (u : UnitTorusL2) :
    ‖Compensate.op hg hs ha u‖ ≤ ‖terminalSmoothing (1/4) s (by norm_num) hs u‖ := by
  let c (k : Grid 4) := ((Real.exp ((1/4)*s*frequency k-Compensate.exponent G s α k)):ℂ)
  have he (k) : ‖c k‖ ≤ 1 := by
    unfold c
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_one_iff.mpr
    have hu : 0 ≤ frequency k := squareSum_nonneg _
    have hl := (abs_le.mp (hg.bound (by norm_num) k)).1
    rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hl
    have hn : frequency k/4 ≤ matrixSymbol G k-α*frequency k := by
      linarith only [hu,hl,mul_le_mul_of_nonneg_right ha hu]
    rw [Compensate.exponent]
    linarith only [mul_le_mul_of_nonneg_left hn hs.le]
  let T : UnitTorusOperator := torusFourierMultiplier c zero_le_one he
  have ht : ‖T‖ ≤ 1 := torusFourierMultiplier_norm_le _ _ _
  have hx : Compensate.op hg hs ha u = T (terminalSmoothing (1/4) s (by norm_num) hs u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T
    rw [Compensate.op,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      terminalSmoothing_repr,← mul_assoc]
    unfold c
    rw [← Complex.ofReal_mul,← Real.exp_add]
    rw [show frequency k = squareSum (periodicFrequency 1 k) from rfl]
    ring_nf
  rw [hx]
  exact ((T.le_of_opNorm_le ht) _).trans_eq (one_mul _)

end Transfer
end Critical.Modes.Anisotropic
