import Critical.OriginJetPrice
import Critical.OriginJetChecks
import Critical.OriginMatrixPrice

/-! Scale, clipping and kinetic factors for the initial matched radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originJetPlateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Shot Outer

theorem plate_strength (hw : w ∈ Plate β J A) (p : Fit N A θ) :
    1 ≤ A*h.data.g^2 ∧ h.data.g^2 ≤ 64/A ∧ h.data.g*Real.sqrt h.data.i.length ≤ 8 := by
  have he : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hh : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hg := h.data.g_positive
  obtain ⟨hl,hu⟩ := Plate.limits hw s.pos.le
  have hn := p.positive.trans_le p.low
  have hs : 2 ≤ h.data.g * Real.sqrt h.data.i.length := by
    rw [he,hh]
    exact Real.two_le_pi.trans hw.2.2.strength.1
  have ht : h.data.g * Real.sqrt h.data.i.length ≤ 8 := by
    rw [he,hh]
    exact hw.2.2.strength.2.trans (by linarith only [Real.pi_le_four])
  have hi := h.data.i.length_pos
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs 2
  have h₂ := pow_le_pow_left₀ (mul_nonneg hg.le (Real.sqrt_nonneg _)) ht 2
  rw [mul_pow,Real.sq_sqrt hi.le,hh] at h₁ h₂
  refine ⟨?_,(le_div_iff₀ s.pos).mpr ?_,ht⟩
  · linarith only [h₁,mul_le_mul_of_nonneg_left (show -w.1 ≤ 2*A by linarith only [hu,hn])
      (sq_nonneg h.data.g)]
  · exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans (h₂.trans_eq (by norm_num))

theorem plate_physical (hw : w ∈ Plate β J A) (p : Fit N A θ)
    (hx : 1600 ≤ root N) (hx' : Real.exp 1 ^ 2 ≤ root N)
    (hj : 2*|J| ≤ root N) (hp : liftFactor q B ≤ root N)
    {t : ℝ} (ht : t = Tangent.Radii.radius N A θ 0 ^ 2) :
    h.data.i.ε^2 ≤ t ∧ t^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) ∧
    Scale (root N) 3 (prefactor s t) ∧ Scale (root N) 3 (t/h.data.i.ε^2) ∧
    Scale (root N) (-49) h.data.g ∧ Scale (root N) (-94) (t*|h.data.c-1|) := by
  have hx₂ : 2 ≤ root N := by linarith only [hx]
  have hx₀ := zero_lt_two.trans_le hx₂
  have hn := zero_lt_one.trans p.positive
  have hi := h.data.i.positive
  have hg := h.data.g_positive
  obtain ⟨hl,hu⟩ := Plate.limits hw s.pos.le
  have hs : 0 < t := ht.symm ▸ sq_pos_of_pos (p.pos (Nat.zero_le _))
  have hk : h.data.i.ε^2 ≤ t := by
    have hc := (p.stretch_range hl hu).1
    change root N / 2 ≤ Tangent.Radii.radius N A θ 0 / Real.exp (-(-w.1)) at hc
    rw [neg_neg] at hc
    have hh := (one_le_div (Real.exp_pos _)).mp (le_trans
      (show 1 ≤ root N/2 by linarith only [hx]) hc)
    rw [ht,data,record_scale,neg_neg]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hh 2
  have h₁ : Scale (root N) 3 (prefactor s t) := by
    refine ⟨hx₂,le_trans (by norm_num) (prefactor_le s hs).1,?_⟩
    rw [ht]
    refine (first_prefactor s p).trans ((mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq ?_)
    rw [show (3:ℤ) = ((3:ℕ):ℤ) by rfl,zpow_natCast]
    ring
  have h₂ : Scale (root N) 3 (t/h.data.i.ε^2) := by
    refine ⟨hx₂,by positivity,?_⟩
    rw [ht]
    refine (h.shot_ratio hw p).trans ((mul_le_mul_of_nonneg_right hx' (sq_nonneg _)).trans_eq ?_)
    rw [show (3:ℤ) = ((3:ℕ):ℤ) by rfl,zpow_natCast]
    ring
  have h₃ : Scale (root N) (-49) h.data.g := by
    have ht' := (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (p.low.trans (hl.trans (record_length h.pos w.2.1).ge))) hg.le).trans
      (h.plate_strength hw p).2.2
    rw [← fifty hn] at ht'
    refine Scale.weak (k:=49) hx₂ hg.le ?_
    apply le_of_mul_le_mul_right _ hx₀
    rw [mul_assoc,← pow_succ,one_mul]
    exact ht'.trans (by linarith only [hx])
  refine ⟨hk,?_,h₁,h₂,h₃,h₂.mass h₃ (Scale.fixed hx₂ (by positivity) hj) hs ?_⟩
  · rw [show t^2/h.data.i.ε^4 = (t/h.data.i.ε^2)^2 by ring]
    refine h₂.sq.le.trans ?_
    change root N^(6:ℤ) ≤ _
    rw [show (6:ℤ) = ((6:ℕ):ℤ) by rfl,zpow_natCast,root,← Real.rpow_mul_natCast hn.le]
    exact (Real.rpow_le_rpow_of_exponent_le p.positive.le (by norm_num :
      (1/100:ℝ)*↑(6:ℕ) ≤ 1/8)).trans (Real.rpow_le_rpow hn.le p.low (by norm_num))
  · rw [data,(values h.pos w.2.1 h.inside).1,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hw.2.2.bound.le.trans (by gcongr; exact le_abs_self _)

end Room
end Gauge
end Critical.Shield.Method.Vary
