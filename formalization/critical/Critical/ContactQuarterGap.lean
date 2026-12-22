import Critical.ContactBridgeTransfer
import Critical.AlarmDiagonalSchur

/-! A weighted estimate for the auxiliary free inverse. It will
be used at half the time of the contact. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Decay
open Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

private theorem diagonal_sum {u v : UnitTorusL2} {b : Grid 4 → ℝ}
    (hv : ∀ k, (torusOperatorFourierBasis 1).repr v k =
      (b k : ℂ) * (torusOperatorFourierBasis 1).repr u k) :
    HasSum (fun k : Grid 4 => b k * ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪v,u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e v k,e u k⟫_ℂ)
      ⟪e v,e u⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map v u]
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e v k,e u k⟫_ℂ).re
  rw [show e v k = (b k : ℂ) • e u k from hv k,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

private theorem parseval (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis 1).repr u k‖^2) (‖u‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((torusOperatorFourierBasis 1).repr u)

theorem free_gap (a : HeatSymbol) (s : ℝ) (u : UnitTorusDomain) :
    (time s)⁻¹*‖(u:UnitTorusL2)‖^2 ≤ (⟪a.screened s a.D u,(u:UnitTorusL2)⟫_ℂ).re := by
  refine hasSum_le (fun k => ?_) ((parseval u).mul_left _) (diagonal_sum (a.regularized_repr s u))
  have hk := cutoffGreenSymbol_pos (time_pos s) (a.pos k)
  have he : a.ω k + correctionSymbol (time s) (a.ω k) =
      (cutoffGreenSymbol (time s) (a.ω k))⁻¹ := by
    rw [← one_div,eq_div_iff hk.ne',mul_comm]
    exact cutoffGreenSymbol_mul_regularized (time_pos s) (a.pos k)
  rw [he]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hk (cutoffGreenSymbol_le_time (a.pos k))) (sq_nonneg _)

variable {G : KineticMatrix} {w k b M : ℝ}

theorem free_weight (hG : matrixCube G (1/8)) {ψ : C(UnitTorus,ℝ)} (hψ : Gauge ψ k)
    (hw : 0 < w) (hc : KernelCost (matrixHeat G hG) w b M)
    (hb : 4*k*w ≤ b) (he : (k*w)^2*(6+M) ≤ 1/2) (u : UnitTorusL2) :
    ‖Decay.weight ψ (green (matrixHeat G hG) (w^2) u)‖ ≤ 2*w^2*‖Decay.weight ψ u‖ := by
  let a := matrixHeat G hG
  let s := -Real.log (Real.sqrt (w^2))
  have ht : time s = w^2 := by unfold time s; rw [neg_neg,Real.exp_log (by positivity),Real.sq_sqrt (sq_nonneg _)]
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  rw [matrixKinetic_eq_heat] at hid
  have hh : Error (a.screened s a.D) ψ ((1/2)/w^2) := by
    have hl : Cost (a.L s) ψ (k^2*M) := hc hψ hb
    have hs (x v : UnitTorusL2) : ⟪a.L s x,v⟫_ℂ = ⟪x,a.L s v⟫_ℂ := a.sym_L s _ _
    apply (hid.add hl hs (a.screened_apply s a.D)).mono
    rw [le_div_iff₀ (sq_pos_of_pos hw)]
    exact le_trans (le_of_eq (by ring)) he
  have hi : IsDomainInverse a.D (matrixKinetic G hG).G := by
    rw [show a.D = _ from (matrixKinetic_eq_heat hG).symm]
    exact (matrixKinetic G hG).inv
  have hgap := free_gap a s
  rw [ht,← one_div] at hgap
  have hp := Decay.weighted (Shield.Alarm.Mass.inverse a hi (t := w^2)) hgap
    (div_lt_div_of_pos_right (by norm_num : (1:ℝ)/2 < 1) (sq_pos_of_pos hw)) hψ.smooth hh u
  rw [show (1/w^2-(1/2)/w^2)⁻¹ = 2*w^2 by
    rw [← sub_div,show (1:ℝ)-1/2 = 1/2 by ring,inv_div]; ring] at hp
  exact hp

end Critical.Trajectory.FirstContact.Contact
