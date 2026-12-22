import Critical.SpatialFourthOccupation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthSlackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {γ T : ℝ} {n : ℕ}

theorem eventual_square (K : ℝ) (hg : 0 < γ) :
    ∀ᶠ A in atTop, K*A^2 ≤ Real.exp (γ*A) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) γ hg).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with A ha
  simp only [Real.rpow_natCast,← mul_assoc,neg_mul] at ha
  rwa [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at ha

theorem sufficient (m : Method q.setup) (hg : 0 < γ) (hg' : γ < β) (C : ℝ) (n : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}, s.Room w → A ≤ -w.1 →
      let D := Real.exp (γ*(-w.1))
      16*Real.sqrt C*(m.C*(⌊A⌋₊:ℝ)+5)^2 ≤ D^2*Real.exp (-γ*A) ∧
      (∀ j < s.grid.k, D*Real.sqrt (s.grid.t (j+1)) ≤ 1/2) ∧
      (↑(n+1+1:ℕ):ℝ)*rangeFactor s ≤ D^2+1 := by
  let k := (↑(n+1+1:ℕ):ℝ)
  filter_upwards [eventual_square (16*Real.sqrt C*(m.C+5)^2) hg,
    PlaneCost.eventual_linear (k*(m.C+4)) hg, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((2*γ+Real.log 2)/(β-γ))] with A he hk h₁ ha s w h hA
  have hl := m.size
  have hw : 0 ≤ A := zero_le_one.trans h₁
  have he' : Real.exp (γ*A) ≤ Real.exp (γ*(-w.1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hA hg.le)
  have hc : m.C*(⌊A⌋₊:ℝ) ≤ m.C*A := mul_le_mul_of_nonneg_left (Nat.floor_le hw) hl.le
  refine ⟨?_,?_,?_⟩
  · have hh : m.C*(⌊A⌋₊:ℝ)+5 ≤ (m.C+5)*A := by linarith only [hc,h₁]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
      (by positivity)).trans ?_
    rw [mul_assoc (16*Real.sqrt C) ((m.C+5)^2) (A^2),← mul_pow] at he
    refine he.trans ?_
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hA hg.le]
  · intro j hj
    have hu : Real.sqrt (s.grid.t (j+1)) ≤ Real.exp (-(β*A)) := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(s.grid.last _ hj).trans_eq ?_⟩
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,one_div,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_neg,Real.exp_le_exp]
    linarith only [(div_le_iff₀ (sub_pos.mpr hg')).mp ha,mul_le_mul_of_nonneg_left h.hi hg.le]
  · have hh : rangeFactor s ≤ (m.C+4)*A := by unfold rangeFactor; linarith only [hc,h₁]
    rw [mul_assoc] at hk
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans (hk.trans
      (he'.trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))))
    exact le_self_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg hg.le (hw.trans hA))) (by decide)

end Room
end Gauge
end Critical.Shield.Method.Vary
