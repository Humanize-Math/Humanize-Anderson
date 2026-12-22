import Critical.AnnulusEvenSignal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusEvenBoardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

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


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "n₀" => (⌊A⌋₊:ℝ)





open Tangent
open Outer.Residual
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open RollingNoise.Six


local notation "η₀" => Gaussian.noiseJet s.surface h.indexScale

def firstWeight (z : ℕ → Ω) :=
  s.reserve + ‖multiplication‖*(‖(1:Field)‖+‖retain‖*(‖h.noise z‖+‖(η₀) z‖))

theorem firstWeight_nn (z : ℕ → Ω) : 0 ≤ h.firstWeight z := by
  have hh := s.reserve_pos
  unfold firstWeight
  positivity

theorem initial_size (hg : ‖w.2.1.2.1‖ ≤ 1) (v : Input) (z : ℕ → Ω) :
    ‖v‖ * s.reserve + ‖h.initialJet v s.surface z‖ ≤ ‖v‖*h.firstWeight z := by
  have he : ‖v.2.1.2.1‖ ≤ ‖v‖ :=
    (norm_fst_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans (norm_snd_le v)))
  have ha : ‖v.2.1.1‖ ≤ ‖v‖ :=
    (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  have hb : ‖-v.1*w.2.1.2.1‖ ≤ ‖v‖ := by
    rw [norm_mul,norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans (norm_fst_le _)
  have hc : ‖Shot.velocityNoise h v z‖ ≤ ‖v‖*(‖h.noise z‖+‖(η₀) z‖) := by
    unfold Shot.velocityNoise
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
      ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))))
  rw [firstWeight,mul_add,initialJet,Shot.rawJet_eq]
  refine add_le_add le_rfl ((multiplication.le_opNorm _).trans ?_)
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    ((retain.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))))
    (norm_nonneg _)).trans_eq ?_
  ring

def basisCharge := Even.listPrice (Module.finBasis ℝ Input)

theorem basisCharge_nn : 0 ≤ basisCharge := Even.listPrice_nn _

theorem tangent_size (hj : j ≤ s.grid.k) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hp : RateProbes s K) (z : ℕ → Ω) (v : Input) :
    ‖h.tangentJet j z v‖ ≤ basisCharge * (1+allGain m K)^s.grid.k * ‖v‖ * h.firstWeight z := by
  have hh := allGain_nn m K
  have hz := h.firstWeight_nn z
  have h₁ : ∀ u : Input, ‖h.jet u s.surface j z‖ ≤
      ‖u‖*((1+allGain m K)^s.grid.k*h.firstWeight z) := by
    intro u
    refine (h.global_jet hj z u hp).trans ?_
    have he := h.initial_size hg u z
    have hu : 0 ≤ ‖u‖ * s.reserve + ‖h.initialJet u s.surface z‖ :=
      add_nonneg (mul_nonneg (norm_nonneg _) s.reserve_pos.le) (norm_nonneg _)
    exact (mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right hh) hj)
      he hu (by positivity)).trans_eq (by ring)
  refine (Even.basis_price (Module.finBasis ℝ Input) (fun u => h.jet u s.surface j)
    z v h₁).trans_eq ?_
  unfold basisCharge
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
