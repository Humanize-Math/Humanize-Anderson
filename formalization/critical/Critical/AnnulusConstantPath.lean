import Critical.AnnulusConstantStart
import Critical.ResetVariational

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantPathBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance annularConstantPathSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularConstantPathBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise


def uniformRate (n l : ℕ) (z : ℕ → Ω) :=
  h.jointRate (coord (n+1)) l z (constantDirection n)

def feedback (j : ℕ) := h.earlierJet j (uniformInput (-w.2.1.2.1))

theorem uniform_split (j : ℕ) (z : ℕ → Ω) :
    h.jet (uniformInput (-w.2.1.2.1)) s.surface j z =
      ((-w.2.1.2.1:ℝ):ℂ) • 1 + h.feedback j z := by
  rw [h.split_derivative]
  simp only [feedback,roughJet,rawJet,uniformInput,zero_smul,smul_zero,zero_mul,map_zero,add_zero,
    neg_zero,zero_add]

theorem uniform_rate (n : ℕ) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.good j z → h.uniformRate n j z =
      h.jet (uniformInput (-w.2.1.2.1)) s.surface j z := by
  induction j with
  | zero =>
    filter_upwards [h.constant_initial n] with z hz
    intro hs
    rw [uniformRate,hz hs.1,h.uniform_split]
    simp only [feedback,earlierJet,Finset.range_zero,Finset.sum_empty,add_zero]
  | succ j ih =>
    filter_upwards [ih (Nat.le_of_succ_le hj),h.joint_step (coord (n+1)) hj] with z hz ht
    intro hs
    have hu := hz ⟨hs.1,fun k hk => hs.2 k (hk.trans (Nat.lt_succ_self _))⟩
    have he := (ht _ (constant_silent n j) (hs.2 j (Nat.lt_succ_self _))).1
    unfold uniformRate at hu ⊢
    rw [he,hu,← h.uniform_mask z _ (-w.2.1.2.1)]
    rfl

theorem uniform_safe (n : ℕ) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe j → h.uniformRate n j z =
      ((-w.2.1.2.1:ℝ):ℂ) • 1 + h.feedback j z := by
  filter_upwards [h.uniform_rate n hj] with z hz
  intro hs
  rw [hz (h.safe_good hs),h.uniform_split]

end Room
namespace Shot

variable (p : s.Shot y) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace y

def tested (U : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :=
  (⟪(a₀).response z,U z ((a₀).response z)⟫_ℂ).re

theorem noise_entry (U : (ℕ → Ω) → UnitTorusOperator) (z : ℕ → Ω) :
    (⟪p.noiseRow h U z e₀, e₀⟫_ℂ).re = p.tested h U z := by
  rw [noiseRow,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_left,green_symm,Complex.conj_ofReal,
    Complex.re_ofReal_mul,← inner_conj_symm,Complex.conj_re,
    ← (a₀).response_charge z (U z),← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (a₀).base_pos.ne'),
    one_mul]
  rfl

theorem calibration_eq :
    p.calibration h = ∫ z, p.tested h (h.uniformRate j₀ j₀) z ∂ν₀ := by
  exact integral_congr_ae (.of_forall fun z => p.noise_entry h (h.uniformRate j₀ j₀) z)

theorem tested_split :
    ∀ᵐ z ∂ν₀, z ∈ h.safe j₀ →
    p.tested h (h.uniformRate j₀ j₀) z =
      -w.2.1.2.1 * ‖(a₀).response z‖^2 + p.tested h (h.feedback j₀) z := by
  filter_upwards [h.uniform_safe j₀ p.bound] with z hz
  intro hs
  simp only [tested,hz hs,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_add_right,inner_smul_right,Complex.add_re,
    Complex.re_ofReal_mul]
  rw [(inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm,
    Complex.ofReal_re]
  rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
