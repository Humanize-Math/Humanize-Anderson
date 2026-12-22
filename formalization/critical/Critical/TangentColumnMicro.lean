import Critical.TangentColumnRestore
import Critical.TangentFlowPulseRounded
import Critical.OriginMassRates

/-! The microscopic point handles arbitrarily high input frequencies. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnMicroInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "e₀" => torusOperatorMode 1
open Shot

def microFee (φ : UnitTorusMollifier) (J : ℝ) :=
  8*Real.sqrt (Outer.energyPrice φ) + 128*|J|

theorem start_size (hp : w ∈ Plate β J A) (hn : 1 ≤ A) :
    s.grid.t 0*h.startCost ≤ microFee φ J * w.2.1.2.1 := by
  obtain ⟨hg,hv,_⟩ := unmarked_strength hp hn
  have he := hp.2.2.strength.2.trans (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 8)
  have he' : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hq := pow_le_pow_left₀ (Real.pi_pos.trans_le hp.2.2.strength.1).le he 2
  rw [mul_pow,Real.sq_sqrt h.pos.le] at hq
  have hh : h.data.g^2*A ≤ 64 := by
    rw [he']
    exact ((mul_le_mul_of_nonneg_left hp.1 (sq_nonneg _)).trans hq).trans_eq (by norm_num)
  have ht := h.noise_control hp hn (he'.symm ▸ hg) hh
  have hu : s.grid.t 0 ≤ h.data.i.ε^2 := by
    rw [s.grid.start,micro,record_length,data,record_scale,← Real.exp_nat_mul]
    have hb := (s.start 0).hb
    refine (div_le_self (Real.exp_pos _).le (by linarith only [hb])).trans ?_
    exact Real.exp_le_exp.mpr (by push_cast;linarith only [hp.2.1])
  have hd := Real.sqrt_pos.mpr (zero_lt_one.trans_le hn)
  apply le_of_mul_le_mul_right _ hd
  rw [mul_assoc (microFee _ _),mul_comm _ h.startCost]
  exact ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu h.startCost_nn) hd.le).trans ht).trans
    (le_mul_of_one_le_right (by positivity) hv)

theorem start_column (hp : w ∈ Plate β J A) (hn : 1 ≤ A)
    (hi : h.data.i.ε * φ.radius < 1 / 2)
    (hy : y ∈ s.grid.arc 0) (ht : radiusTime y = s.grid.t 0) (k : I) :
    let a := h.contact (Nat.zero_le _) hy
    Capped ν₀ 2 (fun z => wash y (planeColumnResidual a z k)) (a.S*(microFee φ J/β*w.2.1.2.1)) := by
  intro a
  have he : a.S = s.grid.t 0 := by
    change Real.exp (- -y)^2 = _
    rw [neg_neg]
    exact ht
  have hb : Capped ν₀ 2 (fun z => a.bare z (e₀ k)) h.startCost := by
    obtain ⟨f,hf,hu⟩ := h.start_test k hi
    refine ⟨f,Bound.of_moment (by decide) hf.pos hf.meas.aestronglyMeasurable ?_ ?_,?_⟩
    · simpa only [Real.norm_eq_abs,sq_abs] using hf.int
    · simp only [Real.norm_eq_abs,sq_abs]
      exact hf.bound
    filter_upwards with z
    have hz := hu z
    dsimp only at hz
    rw [h.potential] at hz
    exact hz
  have hh := a.positive
  have hβ := q.beta
  refine (hb.weighted (by positivity : 0 ≤ a.S*(a.S/β)) ?_).mono ?_
  · filter_upwards with z
    refine (wash_norm y _).trans ?_
    rw [planeColumnResidual,green_plane,wave_formula,smul_add,add_sub_cancel_left,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg (short_pos _ _).le,mul_assoc]
    have hs : shortAt a k ≤ a.S := cutoffGreenSymbol_le_time (a.a.pos k)
    exact mul_le_mul hs (((a.G z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (a.solve z).choose_spec.2 (norm_nonneg _)))
      (norm_nonneg _) hh.le
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hβ,he]
    exact h.start_size hp hn

end Room
end Gauge
end Critical.Shield.Method.Vary
