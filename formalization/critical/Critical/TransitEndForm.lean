import Critical.TransitEndRitz
import Critical.TransitEndDrift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndFormInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w v : Input} {t : ℝ} {j : ℕ}

open scoped ComplexConjugate

theorem kinetic_relative {H : KineticMatrix} (hH : matrixCube H (1/8))
    (ht : 0 < t) (v : State) (u : UnitTorusDomain) :
    |Screen.form (kineticJet v) u| ≤ 8*‖kinetic v‖ * VaryMatrix.kinetic hH t u := by
  let e := (torusOperatorFourierBasis 1).repr
  let b := fun k => matrixSymbol (G v) k - matrixSymbol 1 k
  let f := (u : UnitTorusL2)
  have he : HasSum (fun k : Grid 4 => b k * ‖e f k‖^2) (Screen.form (kineticJet v) u) := by
    have hh : HasSum (fun k : Grid 4 => ⟪e (kineticJet v u) k,e f k⟫_ℂ)
        ⟪e (kineticJet v u),e f⟫_ℂ := lp.hasSum_inner _ _
    rw [e.inner_map_map] at hh
    apply (hh.mapL Complex.reCLM).congr_fun
    intro k
    change _ = (⟪e (kineticJet v u) k,e f k⟫_ℂ).re
    rw [show e (kineticJet v u) k = (b k:ℂ) • e f k from kineticJet_repr v u k,
      inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
    exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e f k))
  have hb (k) : |b k| ≤ 8*‖kinetic v‖ * (matrixSymbol H k + correctionSymbol t (matrixSymbol H k)) := by
    have hp : 0 < correctionSymbol t (matrixSymbol H k) :=
      correctionSymbol_pos ht ((matrixHeat _ hH).pos k)
    have hh : 1+frequency k ≤ 2*matrixSymbol H k := (matrixHeat _ hH).lower k
    refine (matrixSymbol_change (norm_nonneg _) (cube v le_rfl) k).trans ?_
    have hf : frequency k ≤ 2*(matrixSymbol H k + correctionSymbol t (matrixSymbol H k)) :=
      by linarith only [hh,hp]
    exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*‖kinetic v‖ by positivity)).trans_eq (by ring)
  rw [← Real.norm_eq_abs]
  refine he.norm_le_of_bounded ((VaryMatrix.kinetic_sum hH ht u).mul_left (8*‖kinetic v‖)) ?_
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖e f k‖),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb k) (sq_nonneg _)

/-- The physical insertion and the change of the active reference are
kept separate. Each acts on the common physical domain. -/
def movingForm (t : ℝ) (w v : Input) (D : UnitTorusOperator) : Hamiltonian :=
  kineticJet v.2.1 + (drift t w v+D).toLinearMap.comp UnitTorusDomain.subtype

def formPrice (t δ M : ℝ) (v : Input) (D : UnitTorusOperator) :=
  8*‖kinetic v.2.1‖*(1+M*(t/δ)) + (128*‖kinetic v.2.1‖/t+‖D‖)*(t/δ)

theorem formPrice_nonneg {δ M : ℝ} (ht : 0 < t) (hd : 0 < δ) (hm : 0 ≤ M) (v : Input)
    (D : UnitTorusOperator) : 0 ≤ formPrice t δ M v D := by
  unfold formPrice
  positivity

theorem Room.moving_eq (h : s.Room w) (ht : 0 < t) (v : Input) (D : UnitTorusOperator) :
    Screen.form (movingForm t w v D) =
      fun f => principalRate t w v f + Local.quad D (f:UnitTorusL2) := by
  ext f
  change (⟪kineticJet v.2.1 f + (drift t w v + D) (f:UnitTorusL2),(f:UnitTorusL2)⟫_ℂ).re = _
  rw [h.principal_form ht,ContinuousLinearMap.add_apply,inner_add_left,inner_add_left,
    Complex.add_re,Complex.add_re,add_assoc]
  rfl

theorem Room.relative (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
    (v : Input) (D : UnitTorusOperator) :
    let t := s.grid.t (j+1)
    Local.RelativeInsertion h.symbol (h.layer j z) t (movingForm t w v D)
      (formPrice t (10*q.setup.δ) (q.setup.potential/s.startTime) v D) := by
  intro t u
  let E := Local.energy h.symbol (h.layer j z) t u
  let f := (u:UnitTorusL2)
  let δ := 10*q.setup.δ
  let M := q.setup.potential/s.startTime
  have ht : 0 < t := s.grid.pos _
  have hd : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  have hL : δ/t * ‖f‖^2 ≤ E := h.gap hj z u
  have hn : ‖f‖^2 ≤ t/δ * E :=
    (le_of_eq (show ‖f‖^2 = t/δ*(δ/t*‖f‖^2) by field_simp; ring)).trans
      (mul_le_mul_of_nonneg_left hL (by positivity))
  have hp := (Local.quad_bound ((h.stage j).V (restore W z)) f).trans
    (mul_le_mul (h.bounded hj.le _) hn (sq_nonneg _) hm)
  have he : VaryMatrix.kinetic h.cube t u ≤ (1+M*(t/δ))*E := by
    have heq : E = _ := VaryMatrix.split (restore W z) h.cube (h.kinetic_stage j) t u
    rw [add_mul,one_mul,mul_assoc M]
    have hr : -M*(t/δ*E) ≤ Local.quad ((h.stage j).V (restore W z)) f := by
      rw [neg_mul]
      exact (abs_le.mp hp).1
    change E = VaryMatrix.kinetic h.cube t u + Local.quad ((h.stage j).V (restore W z)) f at heq
    linarith only [hr,heq]
  have hB := ((norm_add_le (drift t w v) D).trans
    (add_le_add (h.drift_bound ht v) le_rfl))
  change |(⟪kineticJet v.2.1 u + (drift t w v+D) f,f⟫_ℂ).re| ≤ formPrice t δ M v D * E
  rw [inner_add_left,Complex.add_re,formPrice,add_mul,mul_assoc (8*‖kinetic v.2.1‖),
    mul_assoc (128*‖kinetic v.2.1‖/t+‖D‖)]
  exact (abs_add_le _ _).trans (add_le_add ((kinetic_relative h.cube ht v.2.1 u).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) ((Local.quad_bound _ f).trans
    (mul_le_mul hB hn (sq_nonneg _) (by positivity))))

end Gauge
end Critical.Shield.Method.Vary
