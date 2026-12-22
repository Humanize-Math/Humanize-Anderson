import Critical.AnnulusEvenBoard
import Critical.PivotParameter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeStartLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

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

open Shot
open scoped ContinuousMap

open VaryMatrix
namespace Room
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)


variable {x : State} (a : s.Room (-A,x,0)) {z : ℕ → Ω}

theorem crude_noise (hg : 1 ≤ x.2.1*A) (hz : a.Dry z) :
    ‖retain (a.noise z)‖ ≤ A*(B*Real.exp (2*A)) := by
  have ha := s.pos
  have hi : a.data.i.ε = Real.exp (-(-(-A))) := record_scale a.pos x
  have hd := hz
  unfold Dry raw at hd
  rw [norm_smul,hi,neg_neg,Real.exp_neg,inv_pow,div_inv_eq_mul,← Real.exp_nat_mul] at hd
  push_cast at hd
  have hu : 1 ≤ ‖x.2.1‖*A := hg.trans
    (mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact le_abs_self _) ha.le)
  calc
    _ ≤ ‖x.2.1‖*A*‖retain (a.noise z)‖ := le_mul_of_one_le_left (norm_nonneg _) hu
    _ = A*(‖x.2.1‖*‖retain (a.noise z)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd.le ha.le

def crudeStart (B : ℝ) := ‖multiplication‖*(‖(1:Field)‖+B)

theorem crude_initial (hg : 1 ≤ x.2.1*A) (ha : 1 ≤ A) (hz : a.Dry z) (e : State) :
    ‖a.initialJet (0,e,0) s.surface z‖ ≤ crudeStart B*A*Real.exp (2*A)*‖e‖ := by
  have he : ‖e.2.1‖ ≤ ‖e‖ := (norm_fst_le e.2).trans (norm_snd_le _)
  have hn := a.crude_noise hg hz
  have hp := s.pos
  have hm : 1 ≤ A*Real.exp (2*A) :=
    one_le_mul_of_one_le_of_one_le ha (Real.one_le_exp_iff.mpr (by positivity))
  simp only [initialJet,rawJet,zero_mul,zero_smul,map_zero,smul_zero,add_zero]
  refine (multiplication.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (norm_sub_le _ _) (norm_nonneg _)).trans ?_)
  rw [norm_smul,norm_smul]
  have h₁ := mul_le_mul (norm_fst_le e) (le_mul_of_one_le_right
    (norm_nonneg (1:Field)) hm) (norm_nonneg _) (norm_nonneg e)
  have h₂ := mul_le_mul he hn (norm_nonneg _) (norm_nonneg e)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (norm_nonneg multiplication)).trans_eq ?_
  unfold crudeStart
  ring

def crudeReserve (q : Plan β) (B : ℝ) :=
  (q.setup.potential+1)*Critical.Collar.ratio (2+1) B

theorem crude_reserve (s : Gauge W φ m B A) :
    s.reserve ≤ crudeReserve q B*Real.exp (2*A) := by
  let c := Critical.Collar.ratio (2+1) B
  have hc : 0 < c := Critical.Collar.ratio_pos (by norm_num) (s.start 0).hb
  have ht := s.startTime_pos
  have h₀ : Real.exp (-A)^2 ≤ c*(s.startTime/2) := by
    have hh := Critical.Collar.floor_ratio (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb
      (record s.pos (0:State)).i
    rw [record_scale] at hh
    exact hh
  have h₁ : 1/s.startTime ≤ c*Real.exp (2*A) := by
    rw [div_le_iff₀ ht, mul_right_comm, ← div_le_iff₀ (Real.exp_pos _),one_div,
      ← Real.exp_neg,← mul_neg, two_mul,Real.exp_add,←sq]
    exact h₀.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) hc.le)
  have hv := add_nonneg q.setup.bound zero_le_one
  refine le_trans (b := (q.setup.potential+1)*(1/s.startTime)) ?_
    ((mul_le_mul_of_nonneg_left h₁ hv).trans_eq (mul_assoc _ _ _).symm)
  rw [mul_one_div]
  exact le_rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
