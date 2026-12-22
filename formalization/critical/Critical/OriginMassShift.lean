import Critical.OriginSpectrum
import Critical.ModulationScreen

/-! The pure mass variation is tested against two copies of the
dressed plane wave. Its deterministic part is independent of frequency. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}

def liftOp (z : Z) := a.G z * a.bare z

theorem wave_formula (z : Z) (k : I) :
    (waveAt a z k : H) = e k + liftOp a z (e k) := by
  obtain ⟨_,hr⟩ := Outer.frozen_steps a z
  have he : a.a.shortGreen a.s + (a.G z*a.bare z)*a.a.shortGreen a.s = a.G z := by
    rw [mul_sub,mul_one,← mul_assoc] at hr
    exact (eq_sub_iff_add_eq.mp hr.symm)
  have hh := DFunLike.congr_fun he (e k)
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,a.a.shortGreen_mode,
    map_smul,green_plane,← smul_add] at hh
  exact smul_right_injective H (Complex.ofReal_ne_zero.mpr (short_pos a k).ne') hh.symm

def waveSquare (k : I) (z : Z) :=
  ⟪(waveAt a z k : H),(waveAt a z k : H)⟫_ℂ

abbrev ShiftTests (P : ProbabilityMeasure Z) (X : Z → Op) (k : I) (r C : ℝ) :=
  TestedShifts P (shift (-k)) (e k) X r C

theorem lift_tested (hc : 0 ≤ C) (hV : ShiftTests P a.bare k r D)
    (hG : ∀ z, SmoothAt (shift (-k)) (a.G z) r C) (hr : 0 ≤ r) :
    ShiftTests P (liftOp a) k r (4*(C*D)) := hV.left hG hr hc

def deltaC (F : I → Z → ℂ) (k : I) (z : Z) :=
  F (-k) z - 2*F 0 z + F k z

theorem square_tested (hr : 0 ≤ r)
    (hp : ShiftTests P (liftOp a) k r C) (hm : ShiftTests P (liftOp a) (-k) r C) :
    Majorized P (deltaC (waveSquare a) k) (4*r^2*C*(2+C)) := by
  have h₀ (l : I) := tested_unit P (shift (-l)) (e l)
    ((torusOperatorMode_orthonormal 1).norm_eq_one l).le hr
  unfold ShiftTests at hm
  rw [neg_neg] at hm
  have he := h₀ (-k)
  rw [neg_neg] at he
  have hb := (hp.cost (he.add hm) (shift_dual k)).add ((h₀ k).cost hm (shift_dual k))
  have hh : deltaC (waveSquare a) k = fun z =>
      secondPair (shift (-k)) (shift k) (liftOp a z) (1+liftOp a z) (e k) (e (-k)) +
      secondPair (shift (-k)) (shift k) 1 (liftOp a z) (e k) (e (-k)) := by
    funext z
    simp only [deltaC,waveSquare,wave_formula,secondPair,shift_apply,
      neg_add_cancel,add_neg_cancel,add_zero,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,inner_add_left,inner_add_right]
    simp only [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    ring
  rw [hh]
  convert hb using 1
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
