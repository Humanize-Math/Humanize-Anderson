import Critical.TransitHeatAmount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatVolumeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

private theorem scale_corr {D κ W r s : ℝ} (hd : 0 ≤ D) (hk : 0 < κ)
    (hw : 0 ≤ W) (hs : 0 < s) (h : s ≤ r) (ha : Real.exp (-3*A) ≤ s) :
    corrLoss D κ (W*r) s ≤ D*Real.exp (18*A)*Real.exp (-κ*W) := by
  have he : Real.exp (-18*A) ≤ s^6 := by
    have hu := pow_le_pow_left₀ (Real.exp_pos _).le ha 6
    rw [← Real.exp_nat_mul] at hu
    convert hu using 2
    norm_num
    ring
  have ht : D/s^6 ≤ D*Real.exp (18*A) := by
    refine (div_le_div_of_nonneg_left hd (Real.exp_pos _) he).trans_eq ?_
    rw [neg_mul,Real.exp_neg,div_inv_eq_mul]
  have hv : W ≤ W*r/s := (le_div_iff₀ hs).mpr (mul_le_mul_of_nonneg_left h hw)
  exact mul_le_mul ht (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv (by linarith)))
    (Real.exp_pos _).le (by positivity)

theorem heat_floor (s : Gauge W φ m B A) (ha : 8*(2+1+B+1)+2 ≤ A)
    (hj : j < s.grid.k) : Real.exp (-3*A) ≤ Real.sqrt (s.grid.t (j+1)) := by
  rw [Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le,pow_two,← Real.exp_add,
    show -3*A + -3*A = -6*A by ring]
  refine le_trans ?_ (s.grid.increasing (Nat.zero_le _) hj)
  rw [s.grid.start]
  exact micro_bottom (by norm_num) (s.start 0).hb ha (by rw [record_length]; linarith only [s.pos])

namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) {X η C ε D κ b S : ℝ} {d : ℕ}
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

theorem window_loss (e : Envelope m A d K η C ε X) (hij : i ≤ j) (ht : t₀ ≤ A^d*t₁)
    (ha : 8*(2+1+B+1)+2 ≤ A) (hd : 0 ≤ D) (hk : 0 < κ) (hs : 0 ≤ S)
    (hf : Real.exp (-(2*b/3)*S)*K ≤ Real.exp (-η*A))
    (hg : D*Real.exp (18*A)*Real.exp (-κ*S) ≤ Real.exp (-η*A)) :
    h.windowLoss hj hi z (S*Real.sqrt t₀) D κ ε C b K ≤ X^3*Real.exp (-η*A) := by
  have h₀ := s.grid.pos (j+1)
  have h₁ := s.grid.pos (i+1)
  have h₂ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hij) hj)
  have hu := scale_corr hd hk hs (Real.sqrt_pos.mpr h₀) le_rfl (heat_floor s ha hj)
  have hv := scale_corr hd hk hs (Real.sqrt_pos.mpr h₁) h₂ (heat_floor s ha hi)
  have he := mul_le_mul (h.patch_size hj hi z e hij ht) e.boundary (Real.sqrt_nonneg _)
    (show 0 ≤ 3*X by linarith only [e.large])
  have ht' := s.grid.unit (j+1) hj
  have hp := q.beta
  have hC := e.preimage
  have hc : columnSize (c₀) C ≤ X := by
    rw [columnSize,h.face_time hj,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hC ht') hp.le).trans e.column
  have hw := (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht').trans (e.boundary.trans e.decay)
  have hn := add_le_add (hu.trans hg) (hv.trans hg)
  have hl := mul_le_mul hn (add_le_add hc hw)
    (show 0 ≤ columnSize (c₀) C + t₀*Real.sqrt (ε/(10*q.setup.δ)) by
      unfold columnSize; have := (c₀).positive; positivity)
    (by positivity)
  have hh : 3 + 5*X ≤ X^3 := by
    have hx : 0 ≤ X := by linarith only [e.large]
    linarith only [e.large,hx,mul_le_mul_of_nonneg_right e.large hx,
      mul_le_mul_of_nonneg_right e.large (sq_nonneg X)]
  unfold windowLoss returnLoss
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr h₀).ne']
  linarith only [hf,he,hl,mul_le_mul_of_nonneg_right hh (Real.exp_pos (-η*A)).le]

end Room

end Gauge
end Critical.Shield.Method.Vary
