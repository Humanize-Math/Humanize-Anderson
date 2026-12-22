import Critical.TangentColumnClock

/-! A logarithmic price absorbs both microscopic and activation costs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge

namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



open Cubic.Warm


theorem price_compare {M : ℝ} (hm : 1 ≤ M) :
    Arc.Scale.price M 2 ≤ Arc.Scale.price M 4 := by
  have hp := zero_lt_one.trans_le hm
  unfold Arc.Scale.price Source.scalar
  apply Real.sqrt_le_sqrt
  gcongr
  all_goals norm_num

def resetPrice (β B D : ℝ) := 4*((1+restartFee B)*(D+(4*D+D)/β))

def switchPrice (φ : UnitTorusMollifier) (β J K C : ℝ) :=
  8*(microFee φ J/β)+K*C+8

theorem pulse_price_budget {K C g : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hβ : 0 < β) (hh : w ∈ Plate β J A) (hn : 1 ≤ A)
    (he : g = w.2.1.2.1) :
    let M := -w.1
    let D := switchPrice φ β J K C * Arc.Scale.price M 4
    microFee φ J/β*g ≤ D ∧ K*(C*Arc.Scale.price M 2) ≤ D ∧ A⁻¹ ≤ D := by
  subst g
  intro M D
  have ha := zero_lt_one.trans_le hn
  have hm := hn.trans hh.1
  have hp := Arc.Scale.pos hm 4
  have hu : 0 ≤ microFee φ J := by unfold microFee; positivity
  have hz : w.2.1.2.1 ≤ 8*Arc.Scale.price M 4 := by
    have hg : w.2.1.2.1 * Real.sqrt M ≤ 8 :=
      hh.2.2.strength.2.trans (by linarith only [Real.pi_le_four])
    have hv := Arc.Scale.sqrt_ratio hm 4
    have hl : (1:ℝ) ≤ Real.sqrt ↑(4:ℕ) := by norm_num
    have hm' := Real.sqrt_pos.mpr (zero_lt_one.trans_le hm)
    refine (le_div_iff₀ hm').mpr hg |>.trans ?_
    rw [show (8:ℝ) / Real.sqrt M = 8*(1/Real.sqrt M) by ring]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hl hm'.le).trans hv)
      (by norm_num)
  have he := (unmarked_strength hh hn).2.2.1
  have hf : A⁻¹ ≤ w.2.1.2.1 := by rw [← one_div];exact (div_le_iff₀ ha).mpr he
  unfold D switchPrice
  let Q := microFee φ J/β
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hq : 0 ≤ Arc.Scale.price (-w.1) 4 := hp.le
  have hw : w.2.1.2.1 ≤ 8*Arc.Scale.price (-w.1) 4 := hz
  refine ⟨?_,?_,hf.trans (hw.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg (by norm_num) hQ) (mul_nonneg hK hC))) hq))⟩
  · exact (mul_le_mul_of_nonneg_left hw hQ).trans (by
      rw [← mul_assoc,mul_comm Q]
      exact mul_le_mul_of_nonneg_right
        (le_trans (le_add_of_nonneg_right (mul_nonneg hK hC))
          (le_add_of_nonneg_right (by norm_num))) hq)
  · rw [← mul_assoc]
    exact mul_le_mul ((le_add_of_nonneg_left (mul_nonneg (by norm_num) hQ)).trans
      (le_add_of_nonneg_right (by norm_num))) (price_compare hm) (Arc.Scale.pos hm _).le
        (by positivity)

theorem reset_absorb {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A M g : ℝ}, N ≤ A → A ≤ 2*N → A ≤ M → M ≤ 2*A →
      0 < g → 1 ≤ g*Real.sqrt A → C*Arc.Scale.price M 4 ≤ Cubic.Warm.reach N*g/2 := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (heat_price (by positivity : 0 ≤ 4*C))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (1:ℝ)] with N hN hn
  intro A M g hl hu hM hM' hg hm
  have hp := zero_lt_one.trans_le hn
  have hv := (hp.trans_le hl).trans_le hM
  have hz : 1 ≤ g*Real.sqrt M :=
    hm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) hg.le)
  have he := h₀ M (hN.trans (hl.trans hM)) le_rfl (by linarith only [hv]) hg hz
  have ht : Cubic.Warm.reach M ≤ 4*Cubic.Warm.reach N := by
    unfold Cubic.Warm.reach
    refine (Real.rpow_le_rpow hv.le (show M ≤ 4*N by linarith only [hM',hu])
      (by norm_num : (0:ℝ) ≤ 1/40000000)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right ht hg.le]

end Room
end Gauge
end Critical.Shield.Method.Vary
