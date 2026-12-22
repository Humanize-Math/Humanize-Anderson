import PaperAlignment.PowerMarkedDrift
import PaperAlignment.PowerMarkedWeight
import Critical.AnnulusFreeGradientTwinTape
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar

/-- Exponential dependence on the agreement radius, including the
changes of every earlier decision for the two inputs. -/
theorem matched_marked_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R : ℝ}, D*Real.exp t ≤ R →
      ∀ {z z' : ℕ → Ω}, matchOn j (m.restoredTape W φ h.data.i s.grid j z)
        (m.restoredTape W φ h.data.i s.grid j z') x R →
      let a := h.contact hj.le ht
      ‖markedColumn a z x - markedColumn a z' x‖ ≤ C*Real.exp (-(γ*(R/Real.exp t))) := by
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B hp
  obtain ⟨D,hD,hh⟩ := form_budget q.setup hM hθ
  obtain ⟨C,γ,hC,hγ,hf⟩ := drift_marked_columns q
  let L := Cascade.cost q.setup M 1
  have hL : 0 < L := Cascade.cost_pos q.setup hM zero_lt_one
  refine ⟨D,C*(1+L),min γ (θ/4),hD,by positivity,by positivity,?_⟩
  filter_upwards [hm] with A ha s w h j hj t ht hs x R hR z z' hx a
  have hr := Real.exp_pos t
  have hR' : 0 < R := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have hl := (s.grid.onArc hj.le ht).before
  change s.grid.t j ≤ time (-t) at hl
  rw [time,neg_neg] at hl
  have ht' := ht.2
  rw [Mesh.logPoint,min_eq_left hj] at ht'
  have hu : (Real.exp t)^2 ≤ s.grid.t (j+1) := by
    have hu := Real.exp_le_exp.mpr ht'
    rw [Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at hu
    exact (Real.le_sqrt hr.le (s.grid.pos _).le).mp hu
  obtain ⟨h₁,h₂⟩ := hh s.grid hj hr hl hR
  let e := L*Real.exp (-(θ/4*(R/Real.exp t)))
  have hb (u : UnitTorusDomain) (hu' : Screen.Supported u (testing (R/5) x)) :
      (Real.exp t)^2*‖s.potentialAt j w z (u:H)-s.potentialAt j w z' (u:H)‖ ≤ e*‖(u:H)‖ := by
    have hu'' : Screen.Supported u (testing (R/4) x) :=
      hu'.mono fun _ hv hc => hv (fun hv' => hc
        (Metric.closedBall_subset_closedBall (by linarith only [hR'] : R/5 ≤ R/4) hv'))
    refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
    exact ((ha h hj).potential hj hM hx h₁ hu'').trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have h₃ : dist x x ≤ R/240 := by rw [dist_self]; positivity
  have h₄ : 0 ≤ e := by unfold e;positivity
  rw [markedColumn,markedColumn,← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg a.base_pos.le]
  refine (mul_le_mul (marked_base a) (hf h hj.le ht hs hR'.le h₃ h₄ hb)
    (norm_nonneg _) a.positive.le).trans ?_
  rw [show a.S = (Real.exp t)^2 from h.true_arc_time hj.le ht,
    show (Real.exp t)^2*(C*(Real.exp t)⁻¹^2*(Real.exp (-(γ*(R/Real.exp t)))+e)) =
      C*(Real.exp (-(γ*(R/Real.exp t)))+e) by field_simp]
  rw [mul_assoc C,add_mul,one_mul]
  have hs' : 0 ≤ R / Real.exp t := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs')))
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs')))
      hL.le)) hC.le

end Room
end Gauge
end Critical.Shield.Method.Vary
