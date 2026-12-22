import Critical.ScoreLift
import Critical.ScoreTrial
import Critical.AlarmRawMoving

/-! A normalized physical observation controls the overlap with its
Euclidean source, up to a first-order heat approximation. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable (b : Window) (v : Pulse) (k : RareWeakPDETest)

theorem smoothed (hp : v.p = k.value) (hd : Real.sqrt b.t * v.δ < 1/2)
    (hk : tsupport k.value ⊆ rareCenteredOpenCell b.L) :
    terminalSmoothing v.γ b.t v.time.le b.pos (b.view.adjoint k.asLp) =
      torusTranslationIsometry b.z (v.raw (Real.sqrt b.t)) := by
  rw [←lift b v k hp hd hk,terminalSmoothing_eq_torusFourierHeat,
    Pulse.raw,dif_pos (Real.sqrt_pos.mpr b.pos),PulseLimit.input]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  rw [torusFourierHeat_repr,Stay.repr_shift,Stay.repr_shift,torusFourierHeat_repr,
    Real.sq_sqrt b.pos.le,mul_assoc]

theorem source_overlap {δ H : ℝ} (hd : 0 < δ)
    (hg : Screen.Lower b.a (Screen.form b.A) b.t δ)
    (p : Ray b (4/3*δ)) (hw : b.width ≤ b.radius) (hy : p.y = b.z)
    (h : scoreAt b p.y ≤ 2*H) (hi : ∃ i, b.probes.p i = v.probe (Real.sqrt b.t))
    (hp : v.p = k.value) (hr : Real.sqrt b.t * v.δ < 1/2)
    (hk : tsupport k.value ⊆ rareCenteredOpenCell b.L)
    (q : UnitTorusDomain) (hq : (q:UnitTorusL2) = b.view.adjoint k.asLp)
    (he : b.t * ‖bareDomainOperator 1 q‖ ≤ TestingScale.energy k) :
    |⟪k.asLp,p.image⟫_ℝ| ≤ Real.sqrt (8*δ*(2*H+1))*‖k.asLp‖ + v.γ * TestingScale.energy k := by
  let T := terminalSmoothing v.γ b.t v.time.le b.pos
  have ha : T q = torusTranslationIsometry b.z (v.raw (Real.sqrt b.t)) :=
    (congrArg (fun u => T u) hq).trans (smoothed b v k hp hr hk)
  have hn : ‖v.raw (Real.sqrt b.t)‖ ≤ ‖k.asLp‖ := by
    rw [←(torusTranslationIsometry b.z).norm_map (v.raw _),←ha,hq]
    exact ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (show ‖T‖ ≤ 1 from torusFourierMultiplier_norm_le _ _ _))).trans (b.lift_norm _)
  obtain ⟨i,hi⟩ := hi
  have ht := trial hd hg p hw h i
  have hp' : T q = (‖v.raw (Real.sqrt b.t)‖:ℂ) • b.probes.p i p.y := by
    have hu := norm_ne_zero_iff.mpr (v.raw_nonzero (Real.sqrt_pos.mpr b.pos) hr)
    rw [ha,hi,hy,Pulse.probe,Pulse.normalized,←map_smul,smul_smul,←Complex.ofReal_mul,
      mul_inv_cancel₀ hu,Complex.ofReal_one,one_smul]
  have hi' : |(⟪T q,(p.low.u:UnitTorusL2)⟫_ℂ).re| ≤ Real.sqrt (8*δ*(2*H+1))*‖k.asLp‖ := by
    rw [hp',inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,abs_mul,
      abs_of_nonneg (norm_nonneg _),mul_comm]
    exact mul_le_mul ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt ht)) hn
      (norm_nonneg _) (Real.sqrt_nonneg _)
  have hh : ‖T q - (q:UnitTorusL2)‖ ≤ v.γ*TestingScale.energy k :=
    (smooth_loss v.time.le b.pos q).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he v.time.le)
  have hc := (Complex.abs_re_le_norm ⟪T q - (q:UnitTorusL2),(p.low.u:UnitTorusL2)⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  rw [p.low.unit,mul_one,inner_sub_left,Complex.sub_re,hq,b.lift_pair] at hc
  rw [hq] at hh hi'
  unfold Ray.image
  refine le_trans ?_ (add_le_add hi' (hc.trans hh))
  exact (le_of_eq (congrArg (fun r : ℝ => |r|) (sub_sub_cancel _ _).symm)).trans (abs_sub _ _)

end Critical.Shield.Alarm.Selection

