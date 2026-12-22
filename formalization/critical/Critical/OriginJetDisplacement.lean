import Critical.OriginJetNoise
import Critical.OriginJetBillCost
import Critical.OriginSpectrum

/-! The length velocity of the physical potential is the difference
of two actual multiplication fields on the same underlying sample. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originWaveInputInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open RollingNoise.Six Outer

def lengthMove : Input := (-1,0,0)

variable (d : JetSplit φ)

def fresh (ψ : UnitTorusMollifier) := freeNoise ψ (Seed.copy W 0) h.data.i h.data.g

theorem scalar_swap (c : ℝ) (T : Op) : c • T = (c:ℂ) • T := by
  rw [← one_smul ℂ T,← smul_assoc,Complex.real_smul,mul_one,one_smul]

theorem fresh_symm (ψ : UnitTorusMollifier) (z : ℕ → Ω) (u v : H) :
    ⟪h.fresh ψ z u,v⟫_ℂ = ⟪u,h.fresh ψ z v⟫_ℂ := by
  rw [fresh,freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
      (fun x => Complex.conj_eq_iff_im.mpr (ψ.sample_real (Seed.copy W 0) h.data.i.ε z x))]

theorem rough_eq (z : ℕ → Ω) : h.roughAt z = -h.fresh φ z := by
  have he : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  rw [roughAt,raw,noise,Gaussian.retain_sample,map_smul,scalar_swap,fresh,freeNoise,he]
  rfl

theorem derivative_eq (hi : Real.exp (-(A+2)) < h.data.i.ε) :
    ∀ᵐ z ∂ν₀, h.roughJet lengthMove z =
      -((d.a:ℂ) • h.fresh d.up z - (d.b:ℂ) • h.fresh d.down z) := by
  have he : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hs : (h.indexScale:ℝ) = h.data.i.ε := rfl
  filter_upwards [d.sample_eq (Real.exp_pos _) s.surface_coupled h.indexScale hi] with z hz
  change Gaussian.noiseJet s.surface h.indexScale z = _ at hz
  rw [hs] at hz
  rw [roughJet,Shot.rawJet_eq,Shot.velocityNoise,hz]
  simp only [lengthMove,Prod.fst_zero,Prod.snd_zero,zero_smul,zero_add,neg_neg,one_mul,
    map_sub,map_smul,Gaussian.retain_sample]
  rw [smul_sub,smul_comm w.2.1.2.1 d.a,smul_comm w.2.1.2.1 d.b]
  simp only [fresh,freeNoise,he,scalar_swap]
  rfl

theorem length_initial (z : ℕ → Ω) :
    h.initialJet lengthMove s.surface z = h.roughJet lengthMove z := by
  simp [initialJet,lengthMove,roughJet]

theorem fresh_bound (ψ : UnitTorusMollifier) (z : ℕ → Ω) :
    ‖h.fresh ψ z‖ ≤ h.data.g*‖ψ.sample (Seed.copy W 0) h.data.i.ε z‖ := by
  refine (norm_smul_le (h.data.g:ℂ) (torusMultiplication
    (ψ.sample (Seed.copy W 0) h.data.i.ε z))).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.data.g_positive]
  exact mul_le_mul_of_nonneg_left (torusMultiplication_norm_le _) h.data.g_positive.le

theorem derivative_charge (hi : Real.exp (-(A+2)) < h.data.i.ε) (j : ℕ) (σ : ℝ) :
    ∀ᵐ z ∂ν₀, h.totalBill σ j z * (σ^2*h.weightAt lengthMove z) ≤
      d.a*h.jetBill d.up σ j z + d.b*h.jetBill d.down σ j z := by
  filter_upwards [h.derivative_eq d hi] with z hz
  have he : h.weightAt lengthMove z = ‖h.roughJet lengthMove z‖ := by
    rw [weightAt,h.length_initial]
    change max (‖(0:Lifts.MatrixData)‖*s.reserve) _ = _
    rw [norm_zero,zero_mul,max_eq_right (norm_nonneg _)]
  rw [he,hz,norm_neg]
  have hu (ψ : UnitTorusMollifier) (c : ℝ) (hc : 0 < c) :
      ‖(c:ℂ) • h.fresh ψ z‖ ≤ c*(h.data.g*‖ψ.sample (Seed.copy W 0) h.data.i.ε z‖) := by
    refine (norm_smul_le (c:ℂ) (h.fresh ψ z)).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (h.fresh_bound ψ z) hc.le
  have h₀ := (norm_sub_le _ _).trans (add_le_add (hu d.up _ d.positive) (hu d.down _ d.positive'))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
    (h.totalBill_nn σ j z)).trans_eq ?_
  unfold jetBill
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
