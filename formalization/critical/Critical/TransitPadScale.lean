import Critical.TransitPadClock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPadScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

private theorem pad_margin (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ A : ℝ in atTop, 2*A^n ≤ Real.exp (c*A) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑n) c hc).const_mul 2
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds zero_lt_one)] with A h

  rw [Real.rpow_natCast,←mul_assoc,neg_mul,Real.exp_neg,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at h
  exact h

theorem pad_scale :
    ∀ᶠ A in atTop, ∀ {N C θ : ℝ} (_ : Regime C N θ) (_ : Fit N A θ),
      ∃ k ≤ Tangent.Radii.count N A θ, Real.exp (-A/88) ≤ Tangent.Radii.radius N A θ k ∧
        Tangent.Radii.radius N A θ k ≤ Real.exp (-A/90) := by
  filter_upwards [pad_margin 2 (show (0:ℝ) < 1/88-1/90 by norm_num)] with A ha
  intro N C θ hr p
  let r := Tangent.Radii.radius N A θ
  let L := Tangent.Radii.count N A θ
  have hA := (zero_lt_one.trans p.positive).trans_le p.low
  have he : ∃ k, k ≤ L ∧ Real.exp (-A/88) ≤ r k := by
    refine ⟨L,le_rfl,?_⟩
    unfold r L
    rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.exp_le_exp]
    linarith only [hA]
  classical
  obtain ⟨hk,hl⟩ := Nat.find_spec he
  refine ⟨_,hk,hl,?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find he) with h|h
  · rw [h]
    exact p.origin.2.trans (Real.exp_le_exp.mpr (by linarith only [hA]))
  let i := Nat.find he - 1
  have hi : i+1 = Nat.find he := Nat.sub_add_cancel h
  have hp : i < Nat.find he := by omega
  have ht : r i < Real.exp (-A/88) := not_le.mp fun hh =>
    Nat.find_min he hp ⟨hp.le.trans hk,hh⟩
  have hh : (N^θ)^2 ≤ Real.exp ((1/88-1/90)*A) := by
    refine le_trans ?_ ha
    have hu := (Real.rpow_le_rpow_of_exponent_le p.positive.le p.power_le).trans_eq
      (Real.rpow_one N)
    have h₀ := zero_lt_one.trans p.positive
    exact (pow_le_pow_left₀ (by positivity) (hu.trans p.low) 2).trans
      (by linarith only [sq_nonneg A])
  rw [←hi]
  exact ((div_le_iff₀ (p.pos (hp.le.trans hk))).mp (hr.bounds p (hp.trans_le hk)).2.2).trans
    ((mul_le_mul hh ht.le (p.pos (hp.le.trans hk)).le (Real.exp_pos _).le).trans_eq (by
      rw [←Real.exp_add]; congr 1; ring))

theorem pad_previous (n : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {y : ℝ} (_ : s.Shot y)
      (_ : -Critical.Budget.a*A ≤ y) {j : ℕ},
      j+1 < s.grid.firstFace y →
      s.grid.t (s.grid.firstFace y) ≤ A^n*s.grid.t (j+1) →
      Real.exp (-A/91) ≤ Real.sqrt (s.grid.t (j+1)) := by
  filter_upwards [pad_margin n (show (0:ℝ) < 2/91-2/100 by norm_num)] with A ha
  intro s y p hy j hj ht
  have hL : s.grid.firstFace y < s.grid.k :=
    (show s.grid.firstFace y ≤ _ from le_of_eq (Nat.sub_add_cancel
      (show 1 ≤ s.grid.firstFace y by omega)).symm).trans_lt
        (p.inside (j:=s.grid.firstFace y-1) (by omega))
  have hk : Real.exp y ^ 2 ≤ s.grid.t (s.grid.firstFace y+1) := by
    have hv := Real.exp_le_exp.mpr p.arc.2
    rw [Mesh.logPoint,min_eq_left hL,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at hv
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hv 2).trans_eq (Real.sq_sqrt (s.grid.pos _).le)
  have he := hk.trans (((s.grid.step _ hL).2.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.setup.step,q.setup.small] : 1+q.setup.g ≤ 2)
    (s.grid.pos _).le)).trans (mul_le_mul_of_nonneg_left ht (by norm_num)))
  rw [←Real.exp_nat_mul,←mul_assoc] at he
  apply (Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le).mpr
  rw [←Real.exp_nat_mul]
  have hi := he.trans (mul_le_mul_of_nonneg_right ha (s.grid.pos _).le)
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((2/91-2/100)*A))
  refine le_trans ?_ hi
  rw [←Real.exp_add,Real.exp_le_exp]
  norm_num
  unfold Critical.Budget.a at hy
  linarith only [hy]

end Gauge
end Critical.Shield.Method.Vary
