import Critical.OriginMassShift

/-! Second moments of the initial potential on the actual tapes.
Clamping is a pointwise contraction even on the discarded samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originSourceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def startCost :=
  Real.sqrt (h.data.g^2*(Outer.energyPrice φ/h.data.i.ε^4)) + |h.data.c-1|

theorem startCost_nn : 0 ≤ h.startCost :=
  add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

theorem start_restore (z : ℕ → Ω) :
    -s.potentialAt 0 w z =
      initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1) (h.noise z) := by
  rw [h.potential]
  change -(-initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1)
    (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z))) = _
  rw [neg_neg,restore_field]
  rfl

theorem clip_contraction (z : ℕ → Ω) (f : H) :
    let i := h.data.i
    ‖torusMultiplication (clampedPotential B i.strength i.ε (h.noise z)) f‖ ≤
      ‖Outer.freeNoise φ (Seed.copy W 0) i h.data.g z f‖ := by
  intro i
  let V := clampedPotential B i.strength i.ε (h.noise z)
  have hc (x) : ‖V x‖ ≤ |h.data.g * (h.noise z x).re| := by
    let a := B/i.ε^2
    have ha : 0 ≤ a := div_nonneg (s.start 0).hb.le (sq_nonneg _)
    change ‖((max (-B / i.ε^2) (min a (h.data.g*(h.noise z x).re)) : ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,neg_div,abs_le]
    constructor
    · exact (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans ha) (neg_abs_le _)).trans
        (le_max_right _ _)
    · exact max_le ((neg_nonpos.mpr ha).trans (abs_nonneg _))
        ((min_le_right _ _).trans (le_abs_self _))
  change ‖torusMultiplication V f‖ ≤ ‖(h.data.g:ℂ) • torusMultiplication (h.noise z) f‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe V f,torusMultiplication_coe (h.noise z) f,
    Lp.coeFn_smul (h.data.g:ℂ) (torusMultiplication (h.noise z) f)] with x he hl hm
  rw [he,hm,Pi.smul_apply,hl,norm_smul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hc x).trans ?_) (norm_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

theorem start_test (k : I) (hi : h.data.i.ε * φ.radius < 1 / 2) :
    Tested (ν₁) (fun z => (-s.potentialAt 0 w z) (e k)) h.startCost := by
  have hh := free_test k φ (Seed.copy W 0) h.data.i hi h.data.g
  have ha := (tested_unit (ν₁) 1 (e k)
    ((torusOperatorMode_orthonormal 1).norm_eq_one k).le zero_le_one).zero
  let D := ContinuousMap.const UnitTorus ((h.data.c-1:ℝ):ℂ)
  have hd : Tested (ν₁) (fun _ => torusMultiplication D (e k)) |h.data.c-1| := by
    rw [← mul_one |h.data.c-1|]
    refine ha.image (abs_nonneg _) (fun z => ?_)
    rw [ContinuousLinearMap.one_apply]
    have he : torusMultiplication D (e k) = ((h.data.c-1:ℝ):ℂ) • (e k) := by
      apply Lp.ext
      filter_upwards [torusMultiplication_coe D (e k),Lp.coeFn_smul ((h.data.c-1:ℝ):ℂ)
        (e k)] with x h₁ h₂
      rw [h₁,h₂]
      rfl
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine hh.combine hd fun z => ?_
  rw [h.start_restore,initialEffectivePotential]
  change ‖(torusMultiplicationCLM (L := 1)) (_-D) (e k)‖ ≤ _
  rw [map_sub,ContinuousLinearMap.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (h.clip_contraction z (e k)) le_rfl)

theorem start_shifts (k : I) (hi : h.data.i.ε * φ.radius < 1 / 2)
    (r : ℝ) (hr : 0 ≤ r) :
    Shot.ShiftTests (ν₁) (fun z => -s.potentialAt 0 w z) k r h.startCost := by
  have hz (c : ℝ) (hc : 0 ≤ c) : Tested (ν₁) (fun _ => 0) c :=
    ⟨fun _ => 0,⟨hc,fun _ => le_rfl,measurable_const,integrable_const _,by simp [sq_nonneg]⟩,
     fun _ => (norm_zero).le⟩
  have he (z) : bracket (Outer.Modulation.shift (-k)) (-s.potentialAt 0 w z) = 0 := by
    rw [h.start_restore,initialEffectivePotential,shift_commutes]
  refine ⟨h.start_test k hi,?_,?_⟩
  · simp only [he,ContinuousLinearMap.zero_apply]
    exact hz _ (mul_nonneg hr h.startCost_nn)
  · simp only [double,he,show bracket (Outer.Modulation.shift (-k)) 0 = 0 by rw [Outer.Modulation.bracket,zero_mul,mul_zero,sub_zero],
      ContinuousLinearMap.zero_apply]
    exact hz _ (mul_nonneg (sq_nonneg _) h.startCost_nn)

end Room
end Gauge
end Critical.Shield.Method.Vary
