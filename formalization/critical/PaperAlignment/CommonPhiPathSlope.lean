import PaperAlignment.CommonPhiGate
import Critical.AnnulusEvenGrowth

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPathSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Gauge Gauge.Shot Gauge.Room

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ

namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
open scoped ContinuousMap
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

open scoped ComplexConjugate

/-- The diagonal may have an arbitrary reference heat symbol, fixed when
differentiating. Its positivity controls the bare kinetic derivative. -/
theorem kinetic_diagonal (a : RealAxis.HeatSymbol) {H₁ : KineticMatrix} (hH : matrixCube H₁ (1/8))
    (ht : 0 < t) (v : State) (u : UnitTorusDomain) :
    |Screen.form (kineticJet v) u| ≤ 8*‖kinetic v‖ * diagonal a hH t u := by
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
  have hb (k) : |b k| ≤ 8*‖kinetic v‖ * (matrixSymbol H₁ k + correctionSymbol t (a.ω k)) := by
    have hp : 0 < correctionSymbol t (a.ω k) :=
      correctionSymbol_pos ht (a.pos k)
    have hh : 1+frequency k ≤ 2*matrixSymbol H₁ k := (matrixHeat _ hH).lower k
    refine (matrixSymbol_change (norm_nonneg _) (cube v le_rfl) k).trans ?_
    have hf : frequency k ≤ 2*(matrixSymbol H₁ k + correctionSymbol t (a.ω k)) :=
      by linarith only [hh,hp]
    exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*‖kinetic v‖ by positivity)).trans_eq (by ring)
  rw [← Real.norm_eq_abs]
  refine he.norm_le_of_bounded ((diagonal_sum a hH ht u).mul_left (8*‖kinetic v‖)) ?_
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖e f k‖),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb k) (sq_nonneg _)

theorem sensor_relative (hj : j < s.grid.k) (z : Space Ω)
    (v : Input) (D : UnitTorusOperator) :
    let t := s.grid.t (j+1)
    Local.RelativeInsertion (decisionMatrix) (h.layer j z) t (kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype)
      (formPrice t (10*q.setup.δ) (q.setup.potential/s.startTime) v D) := by
  intro t u
  let E := Local.energy (decisionMatrix) (h.layer j z) t u
  let f := (u:UnitTorusL2)
  let δ := 10*q.setup.δ
  let M := q.setup.potential/s.startTime
  have ht : 0 < t := s.grid.pos _
  have hd : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  have hL : δ/t * ‖f‖^2 ≤ E := h.decision_gap hj z u
  have hn : ‖f‖^2 ≤ t/δ * E :=
    (le_of_eq (show ‖f‖^2 = t/δ*(δ/t*‖f‖^2) by field_simp; ring)).trans
      (mul_le_mul_of_nonneg_left hL (by positivity))
  have hp := (Local.quad_bound ((h.stage j).V z) f).trans
    (mul_le_mul (h.allowed.phiBounded hₐ hj.le z) hn (sq_nonneg _) hm)
  obtain ⟨hG,hs⟩ := h.allowed.phiSymbol hₐ j
  have he : diagonal (decisionMatrix) hG t u ≤ (1+M*(t/δ))*E := by
    have heq : E = diagonal (decisionMatrix) hG t u + Local.quad ((h.stage j).V z) f :=
      tracked_split _ z hG hs t u
    rw [add_mul,one_mul,mul_assoc M]
    have hr : -M*(t/δ*E) ≤ Local.quad ((h.stage j).V z) f := by
      rw [neg_mul]
      exact (abs_le.mp hp).1
    linarith only [hr,heq]
  have hB : ‖D‖ ≤ 128*‖kinetic v.2.1‖/t + ‖D‖ :=
    le_add_of_nonneg_left (by positivity)
  change |(⟪kineticJet v.2.1 u + D f,f⟫_ℂ).re| ≤ formPrice t δ M v D * E
  rw [inner_add_left,Complex.add_re,formPrice,add_mul,mul_assoc (8*‖kinetic v.2.1‖),
    mul_assoc (128*‖kinetic v.2.1‖/t+‖D‖)]
  exact (abs_add_le _ _).trans (add_le_add ((kinetic_diagonal (decisionMatrix) hG ht v.2.1 u).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) ((Local.quad_bound _ f).trans
    (mul_le_mul hB hn (sq_nonneg _) (by positivity))))

theorem capped_slope (hj : j < s.grid.k) (z : Space Ω) (v : Input) (D : Op)
    (S : Set UnitTorus) (p : H) (hp : h.value j z S p ≤ K) :
    |h.slope j z v D S p| ≤
      2*(K+1)*formPrice τ (δ₀) (q.setup.potential/s.startTime) v D := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hg := h.decision_gap hj z
  let f := (Local.maximizing S p ht hc hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.layer j z) τ S p f :=
    (Local.maximizing S p ht hc hg).choose_spec
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  let R := formPrice τ (δ₀) (q.setup.potential/s.startTime) v D
  have hR : 0 ≤ R := formPrice_nonneg ht hc hm _ _
  let Q (n : ℕ) := -(Screen.form (kineticJet v.2.1) (f n) + Local.quad D (f n:H))
  have hr := (h.sensor_relative hj z v D).cauchy ht hc hg hR hf
  rw [sensor_split] at hr
  have h₁ : Tendsto Q atTop (𝓝 (limUnder atTop Q)) := hr.tendsto_limUnder
  let V := Local.value (decisionMatrix) (h.layer j z) τ S p
  have h₂ : V ≤ K*τ := (div_le_iff₀ ht).mp hp
  have h₃ : |limUnder atTop Q| ≤ R*(2*(V+τ)) := by
    refine le_of_tendsto h₁.abs ?_
    filter_upwards [hf.2.eventually (lt_mem_nhds (sub_lt_self V ht))] with n hn
    have hu : Local.close (decisionMatrix) (h.layer j z) τ S p (f n) τ :=
      ⟨hf.1 n,by exact (sub_le_comm.mp (le_of_lt hn))⟩
    have he := h.sensor_relative hj z v D (f n)
    rw [sensor_split] at he
    unfold Q
    rw [abs_neg]
    exact he.trans (mul_le_mul_of_nonneg_left (hu.bounded ht hc hg) hR)
  rw [slope,Local.derivative,dif_pos (And.intro ht (And.intro hc hg)),sensor_split,abs_div,abs_of_pos ht]
  refine (div_le_iff₀ ht).mpr (h₃.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) (by norm_num)) hR).trans_eq ?_))
  unfold R
  ring

end PhiPlane
end Critical.Shield.Prescribed
