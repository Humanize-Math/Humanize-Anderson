import PaperAlignment.CommonPhiPathSlope
import PaperAlignment.CommonPhiDynamic
import Critical.AnnulusFrozenSaturation

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPathGrowthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open private admissible_activate admissible_first admissible_score admissible_patch from Critical.AnnulusFrozenSaturation

/-- Probe norms need not be bounded. In the saturated region the outer
derivative vanishes, and in the remaining region each value is bounded. -/
theorem capped_rate (hj : j < s.grid.k) (z : Space Ω) (v : Input) (D : Op) (x : UnitTorus) :
    |h.maskRate j z v D x| ≤ responseGain m * (2*(2*m.H+1+1)*
      formPrice τ (δ₀) (q.setup.potential/s.startTime) v D) := by
  let L := switch_exists.choose
  have hL : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have hh := m.pos
  have hR := formPrice_nonneg (s.grid.pos (j+1)) (mul_pos (by norm_num : (0:ℝ)<10) q.setup.pos)
    (div_nonneg q.setup.bound s.startTime_pos.le) v D
  rw [← Real.norm_eq_abs,maskRate,responseGain,mul_assoc]
  refine (admissible_activate hL hs _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (admissible_patch m.d _ (by positivity) x ?_) (by positivity))
  intro y _
  rcases le_or_gt (2*m.H) (score (h.vector j z y)) with h₁|h₁
  · have hm : IsLocalMax (first m.H) (score (h.vector j z y)) := by
      refine .of_forall fun _ => ?_
      rw [first_on hh h₁]
      exact Real.smoothTransition.le_one _
    rw [outputRate,hm.fderiv_eq_zero,ContinuousLinearMap.zero_apply,norm_zero]
    positivity
  refine (admissible_first hL hs hh _ _).trans
    (mul_le_mul_of_nonneg_left ((admissible_score _ _).trans ?_) (by positivity))
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  exact h.capped_slope hj z v D _ _ (by
    change h.vector j z y i ≤ 2*m.H+1
    linarith only [h₁,score_lower (h.vector j z y) i])

theorem insert_norm (hₐ : matrixCube Gₐ (1/8)) (s : Gauge W φ m B A) (j : ℕ)
    (Q : C(UnitTorus,ℝ)) {H : ℝ} (hh : 0 ≤ H) (hu : ∀ x, |Q x| ≤ H) :
    ‖phiInsert s hₐ j Q‖ ≤ priceAt s j * H := by
  let t := s.grid.t (j+1)
  have ht := s.grid.pos (j+1)
  let T := Phi.operator hₐ ht s.rolling_good.2.1.1
  have hf : ‖T‖ ≤ 1 := Phi.contract hₐ ht s.rolling_good.2.1.1
  have hc := multiplication_variation Q 0 hh (fun x => by simpa using hu x)
  rw [← sub_zero (phiInsert s hₐ j Q),← map_zero (phiInsert s hₐ j)]
  have hp := div_nonneg q.setup.nonneg ht.le
  refine (correction_variation q.setup.M t T (Screen.multiplication Q)
    (Screen.multiplication 0)).trans (mul_le_mul ?_ hc (norm_nonneg _) hp)
  rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg hp]
  exact (mul_le_of_le_one_right (mul_nonneg hp (norm_nonneg _)) hf).trans
    (mul_le_of_le_one_right hp hf)

def fixedGain (m : Method q.setup) :=
  q.setup.M * (responseGain m * (2*(2*m.H+1+1)*137)) / (10*q.setup.δ)

theorem fixedGain_nonneg (m : Method q.setup) : 0 ≤ fixedGain m := by
  have hp := q.setup.pos
  have hh := responseGain_nonneg m
  have hn := q.setup.nonneg
  have hm := m.pos
  unfold fixedGain
  positivity

theorem global_update (hj : j < s.grid.k) (z : Space Ω) {v : Input} {D : Op} {η : ℝ}
    (hv : ‖v‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η) :
    ‖phiInsert s hₐ j (h.maskRate j z v D)‖ ≤ fixedGain m * η := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hd
  have hu := responseGain_nonneg m
  have hm := m.pos
  let L := 2*(2*m.H+1+1)*(137*η*(τ/(δ₀)))
  have hl : 0 ≤ L := by unfold L; positivity
  refine (insert_norm hₐ s j _ (mul_nonneg hu hl) ?_).trans_eq ?_
  · intro x
    exact (h.capped_rate hj z v D x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (price_velocity hj hv hd) (by positivity)) hu)
  unfold priceAt L fixedGain
  field_simp
  ring

theorem global_jet (hj : j ≤ s.grid.k) (z : Space Ω) (v : Input) :
    ‖h.jet j v s.surface z‖ ≤ (1+fixedGain m)^j *
      (‖v‖ * s.reserve + ‖h.toPosition.initialJet v s.surface z‖) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)
  | succ j ih =>
    let U := ‖v‖ * s.reserve + ‖h.toPosition.initialJet v s.surface z‖
    have hh := fixedGain_nonneg m
    have hu : ‖v‖ * s.reserve ≤ U := le_add_of_nonneg_right (norm_nonneg _)
    have h₀ : 0 ≤ U := (mul_nonneg (norm_nonneg _) s.reserve_pos.le).trans hu
    have hv : ‖v‖ * s.reserve ≤ (1+fixedGain m)^j*U :=
      hu.trans (le_mul_of_one_le_left h₀ (one_le_pow₀ (le_add_of_nonneg_right hh)))
    have hd := ih (Nat.le_of_succ_le hj)
    change ‖h.jet j v s.surface z + phiInsert s hₐ j (h.maskRate j z v (h.jet j v s.surface z))‖ ≤ _
    refine ((norm_add_le _ _).trans (add_le_add hd (h.global_update hj z hv hd))).trans_eq ?_
    unfold U
    ring

end PhiPlane
end Critical.Shield.Prescribed
