import Critical.AlarmFluxClock
import Critical.AlarmMassState

/-! The gap bounds the marked constant mode independently of the size
of the microscopic multiplication operator. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem state_constant {w δ : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    (p : Medium a d (w^2) δ) (hw : 0 < w) (hu : w^2 ≤ 1) (hd : 0 < δ)
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    (hk : d.D = (matrixKinetic G hG).D) (ha : a = matrixHeat G hG) :
    ‖p.state unitVector‖ ≤ 2/δ := by
  let c := 1+correctionSymbol (w^2) 1
  have he : Alarm.diagonal a d (w^2) (Stay.wave 0) = (c:ℂ) • unitVector := by
    unfold Alarm.diagonal
    rw [hk,ha]
    exact Mass.diagonal_unit hG hw
  have hh : ‖Alarm.diagonal a d (w^2) (Stay.wave 0)‖ = c := by
    have hc : 0 ≤ c := add_nonneg zero_le_one
      (correctionSymbol_pos (sq_pos_of_pos hw) zero_lt_one).le
    rw [he,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc,
      show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,mul_one]
  rw [show p.state unitVector = _ from p.solve (Stay.wave 0)]
  refine (p.step.R.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (p.R_norm hd) (norm_nonneg _)).trans ?_)
  rw [hh,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  have hc := mul_le_mul_of_nonneg_left (correctionSymbol_le_inv_time
    (sq_pos_of_pos hw) zero_lt_one) (sq_nonneg w)
  rw [mul_inv_cancel₀ (sq_pos_of_pos hw).ne'] at hc
  unfold c
  linarith only [hu,hc]

theorem constant_bound (r : Scan.Track v) (ho : v.p.Origin W φ L B)
    (hj : j ≤ r.k) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    |meanJ r j x| ≤ (2/(10*q.setup.δ))^2 := by
  have ht := (r.interval hx).2.trans (v.p.r.unit _ ((hj.trans r.prior).trans_lt v.inside))
  obtain ⟨G,hG,hk,ha⟩ := ho.reference j
  rw [meanJ,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const ((2/(10*q.setup.δ))^2))
    (.of_forall fun z => ?_)).trans_eq (by simp)
  obtain ⟨p⟩ := r.exists_field ho.regular hj hx z
  change ‖(⟪unitVector,Flux.field v j true x z unitVector⟫_ℂ).re‖ ≤ _
  rw [Flux.state_pair ho p,← real_pair,real_inner_self_eq_norm_sq,
    Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (state_constant (Flux.medium p)
    (Real.exp_pos _) ht (mul_pos (by norm_num) q.setup.pos) hk ha) _

end Critical.Shield.Alarm.OffBall.Source.Mark

