import Critical.OriginJetDisplacement
import Critical.OriginNoiseMeter

/-! Identification of the second difference of the length derivative
as the two short-wave errors and the actual earlier-mask derivative. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originWaveFormulaInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc
open Outer Outer.Modulation RollingNoise.Six Room
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
variable (d : JetSplit φ)
local notation "v₀" => lengthMove

def freshQuad (ψ : UnitTorusMollifier) (k : I) (z : ℕ → Ω) :=
  (⟪h.fresh ψ z (waveAt (c₀) z k : H),(waveAt (c₀) z k : H)⟫_ℂ).re

def bornQuad (ψ : UnitTorusMollifier) (k : I) (z : ℕ → Ω) :=
  (⟪h.fresh ψ z ((c₀).a.shortGreen (c₀).s (h.fresh φ z (e k))),e k⟫_ℂ).re

def lengthResidual (k : I) (z : ℕ → Ω) :=
  (h.safe (k₀)).indicator (p.responseAt h v₀ k) z - p.quadraticAt h v₀ k z

def shortWave (ψ : UnitTorusMollifier) (k : I) :=
  shortDelta k (h.safe (k₀)) (bornWave (c₀) φ (Seed.copy W 0) h.data.i h.data.g)
    (liftOp (c₀)) (h.fresh ψ)

theorem length_response (z : ℕ → Ω) (hz : h.roughJet v₀ z =
    -((d.a:ℂ) • h.fresh d.up z - (d.b:ℂ) • h.fresh d.down z)) (k : I) :
    p.responseAt h v₀ k z =
      d.a*p.freshQuad h d.up k z - d.b*p.freshQuad h d.down k z -
        (p.insertionAt h v₀ k z).re := by
  have he (f : UnitTorusDomain) : kineticJet lengthMove.2.1 f = 0 := by
    have hh := kineticJet_bound lengthMove.2.1 f
    have hv : Trajectory.Body.kinetic lengthMove.2.1 = 0 := rfl
    rw [hv,norm_zero,mul_zero,zero_mul] at hh
    exact norm_le_zero_iff.mp hh
  rw [response_test,initial_split,h.length_initial,hz,testingAt,he,zero_add]
  simp only [freshQuad,insertionAt,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_add_left,inner_sub_left,
    inner_neg_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.sub_re,
    Complex.neg_re,Complex.re_ofReal_mul]
  ring

theorem length_born (z : ℕ → Ω) (hz : h.roughJet v₀ z =
    -((d.a:ℂ) • h.fresh d.up z - (d.b:ℂ) • h.fresh d.down z)) (k : I) :
    p.quadraticAt h v₀ k z =
      2*(d.a*p.bornQuad h d.up k z - d.b*p.bornQuad h d.down k z) := by
  have he (ψ : UnitTorusMollifier) (x : H) :
      (⟪h.fresh ψ z (e k),x⟫_ℂ).re = (⟪h.fresh ψ z x,e k⟫_ℂ).re := by
    rw [h.fresh_symm,← inner_conj_symm,Complex.conj_re]
  rw [quadraticAt,hz,h.rough_eq]
  simp only [bornQuad,mixedAt,potentialCross,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_neg,inner_sub_left,
    inner_neg_left,inner_neg_right,inner_smul_left,Complex.conj_ofReal,Complex.sub_re,
    Complex.neg_re,Complex.re_ofReal_mul,he]
  ring

theorem shortWave_eq (z : ℕ → Ω) (ψ : UnitTorusMollifier) (k : I) :
    p.shortWave h ψ k z =
      (h.safe (k₀)).indicator (fun z => p.freshQuad h ψ (-k) z -
        2*p.freshQuad h ψ 0 z + p.freshQuad h ψ k z) z -
      2*(p.bornQuad h ψ (-k) z - 2*p.bornQuad h ψ 0 z + p.bornQuad h ψ k z) := by
  simp only [shortWave,shortDelta,pairDelta_apply,two_mul,Complex.sub_re,Complex.add_re,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    freshQuad,Room.fresh,bornQuad,bornWave,wave_formula]

theorem length_split (z : ℕ → Ω) (hz : h.roughJet v₀ z =
    -((d.a:ℂ) • h.fresh d.up z - (d.b:ℂ) • h.fresh d.down z)) (k : I) :
    p.lengthResidual h (-k) z - 2*p.lengthResidual h 0 z + p.lengthResidual h k z =
      d.a*p.shortWave h d.up k z - d.b*p.shortWave h d.down k z -
        (h.safe (k₀)).indicator (fun z => (deltaC (p.insertionAt h v₀) k z).re) z := by
  by_cases hs : z ∈ h.safe (k₀) <;>
    simp only [lengthResidual,shortWave_eq,hs,indicator,ite_true,ite_false,not_false_eq_true,
      p.length_response h d z hz,p.length_born h d z hz,deltaC,Complex.add_re,Complex.sub_re,
      two_mul] <;> ring

end Shot
end Gauge
end Critical.Shield.Method.Vary
