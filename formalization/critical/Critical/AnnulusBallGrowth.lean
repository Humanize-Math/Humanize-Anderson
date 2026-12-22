import Critical.AnnulusBallWalk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallGrowthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

open Shot.Backheat Room
variable {i l p o r : ℕ} {D : ℝ} 
local notation "σ₀" => scaling w A (r₀) X
local notation "τ" => s.startTime

variable {b : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem row_growth (s : Gauge W φ m B A)
    (hN : 1 ≤ N) (hn : N ≤ A) (hm : |M| ≤ A) (hR : Reading.report_bound.choose ≤ A)
    (hβ : 3*(4/β^2) ≤ A) (hq : q.setup.potential ≤ A) (o : ℕ) :
    rowPrice s M N o ≤ A^(16+o) := by
  have ha := s.large
  have hp := s.pos
  have h₁ : 2*(|M*Real.log N|+1) ≤ A^3 := by
    have hu := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hN)).trans
      ((sub_le_self _ zero_le_one).trans hn)
    rw [abs_mul,abs_of_nonneg (Real.log_nonneg hN)]
    have hb := mul_le_mul hm hu (Real.log_nonneg hN) hp.le
    nlinarith only [ha,hb,mul_le_mul_of_nonneg_right ha (sq_nonneg A)]
  have he : Shot.readingCost (M*Real.log N) ≤ A^13 :=
    (mul_le_mul hR (pow_le_pow_left₀ (by positivity) h₁ 4)
      (by positivity) hp.le).trans_eq (by ring)
  have hc : orbital s o ≤ A^(2+o) := by
    have hv : 1 ≤ A^o := one_le_pow₀ (by linarith only [ha])
    have h₂ : β ≤ 1 := by linarith only [q.short]
    have h₃ : β+q.setup.potential*A^o+1 ≤ (A+2)*A^o := by
      linarith only [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ A^o),h₂,hv]
    rw [pow_add,orbital]
    nlinarith only [h₃,mul_le_mul_of_nonneg_right
      (show 8*(A+2)+2 ≤ A^2 by nlinarith only [ha]) (by positivity : 0 ≤ A^o)]
  have hz := orbital_nn s o
  exact (mul_le_mul he (mul_le_mul hβ hc hz hp.le) (by positivity)
    (by positivity)).trans_eq (by rw [pow_add,pow_add];ring)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem transfer_growth (s : Gauge W φ m B A)
    (hr : rowPrice s M N o ≤ A^(16+o))
    (h₁ : 2+Even.pairCost p*2 ≤ A) (b : ℕ) :
    1+transferPrice s M N p o b ≤ A^(b+38+o)*Real.exp (8*A/(2*p)) := by
  have ha := s.large
  have hp := s.pos
  have h₂ : 1 ≤ A := by linarith only [ha]
  have h₃ : 4*A*(2+Even.pairCost p*2) ≤ A^3 :=
    (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg A)])
  have h₄ : transferPrice s M N p o b ≤ A^(b+37+o)*Real.exp (8*A/(2*p)) := by
    have h₅ := rowPrice_nn s M N o
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos (8*A/(2*p))).le)
      (by positivity : 0 ≤ A^b * (A^17*A))) hr h₅ (by positivity)).trans_eq ?_
    simp only [pow_add]
    ring
  let T := A^(b+37+o)*Real.exp (8*A/(2*p))
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₂)
    (Real.one_le_exp_iff.mpr (by positivity))
  refine le_trans (b:=A*T) (by nlinarith only [ht,ha,show transferPrice s M N p o b ≤ T from h₄])
    (le_of_eq ?_)
  unfold T; simp only [pow_add]; ring


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem finite_budget (a b k : ℕ) {p : ℕ} (h₁ : 0 < p) (h₂ : 204800*k ≤ p) :
    ∀ᶠ A : ℝ in atTop, ∀ {D : ℝ} {i : ℕ}, i ≤ k → 1 ≤ D →
    D ≤ A^b * Real.exp (8*A/(2*p)) → D^i * A^a ≤ Real.exp (A/25600) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(b*k+a:ℕ)) (1/51200)
      (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with A ha hu
  intro D i hi hd he
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hu
  have hx : (k:ℝ)*(8*A/(2*p)) ≤ A/51200 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right
      (show 204800*(k:ℝ) ≤ p by exact_mod_cast h₂) ha.le]
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hd hi).trans
    (pow_le_pow_left₀ (zero_le_one.trans hd) he k)) (by positivity : 0 ≤ A^a)).trans ?_
  rw [mul_pow,←pow_mul,mul_right_comm,← pow_add,←Real.exp_nat_mul]
  exact (mul_le_mul hu (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le
    (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add];ring_nf)

end Board
end Gauge
end Critical.Shield.Method.Vary

