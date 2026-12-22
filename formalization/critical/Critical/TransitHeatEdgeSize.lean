import Critical.TransitHeatCompare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatEdgeSizeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem scale_edge {D κ W r s : ℝ} (hd : 0 ≤ D) (hk : 0 < κ)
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


namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : i < j) (z : ℕ → Ω)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => Contact.S (h.contact hj.le hy)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ
local notation "w₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


variable {X η C ε D κ b S : ℝ} {d : ℕ}

theorem edge_loss (e : Envelope m A d K η C ε X) (ht : s.grid.t (j+1) ≤ A^d*t₁)
    (ha : 8*(2+1+B+1)+2 ≤ A) (hd : 0 ≤ D) (hk : 0 < κ) (hs : 0 ≤ S)
    (hf : Real.exp (-(2*b/3)*S)*C ≤ Real.exp (-η*A))
    (hg : D*Real.exp (18*A)*Real.exp (-κ*S) ≤ Real.exp (-η*A)) :
    h.edgeTail hj hy hi z (S*Real.sqrt t₀) D κ ε C b ≤ X^3*Real.exp (-η*A) := by
  have h₀ := (c₀).positive
  have h₁ := s.grid.pos (i+1)
  have h₂ := Real.sqrt_le_sqrt (h.shot_order hj hy hi)
  have ho := heat_floor s ha (hi.trans hj)
  have hu := scale_edge hd hk hs (Real.sqrt_pos.mpr h₀) le_rfl (ho.trans h₂)
  have hv := scale_edge hd hk hs (Real.sqrt_pos.mpr h₁) h₂ ho
  have he := mul_le_mul (h.edge_size hj hy hi z e ht) e.boundary (Real.sqrt_nonneg _)
    (show 0 ≤ 4*X by linarith only [e.large])
  have ht' := h.shot_unit hj hy
  have hp := q.beta
  have hC := e.preimage
  have hc : columnSize (c₀) C ≤ X := by
    rw [columnSize,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hC ht') hp.le).trans e.column
  have hw := (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht').trans (e.boundary.trans e.decay)
  have hn := add_le_add (hu.trans hg) (hv.trans hg)
  have hl := mul_le_mul hn (add_le_add hc hw)
    (show 0 ≤ columnSize (c₀) C + t₀*Real.sqrt (ε/γ) by
      unfold columnSize; positivity)
    (by positivity)
  have hh : 3 + 6*X ≤ X^3 := by
    have hx : 0 ≤ X := by linarith only [e.large]
    linarith only [e.large,hx,mul_le_mul_of_nonneg_right e.large hx,
      mul_le_mul_of_nonneg_right e.large (sq_nonneg X)]
  unfold edgeTail edgeLoss
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr h₀).ne']
  linarith only [hf,he,hl,mul_le_mul_of_nonneg_right hh (Real.exp_pos (-η*A)).le]

end Room

end Gauge
end Critical.Shield.Method.Vary
