import PaperAlignment.PowerConvex
import Critical.AnnulusPowerEvents


noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenRatioFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenRatioProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
open Moment
variable (eP : ℕ) {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}
open Reset Method.MeanPath Deep
open private exp_half from Critical.TangentQuarticScales

def ageEven (M : ℝ) := ⌈(2*((eP:ℝ)+50))*Real.log M⌉₊

theorem ratio_large_even (hm : 1 ≤ M) (hi : ageEven eP M < i) (t : ℝ) :
    stepRadius t i ≤ stepRadius t (i - ageEven eP M) ∧
    M^(eP+50)*stepRadius t i ≤ stepRadius t (i - ageEven eP M) := by
  have hM : 0 < M := by linarith
  rw [← dyadic_ratio hi.le]
  refine ⟨le_mul_of_one_le_left (step_pos t i).le (one_le_pow₀ (by norm_num)),
    mul_le_mul_of_nonneg_right ?_ (step_pos t i).le⟩
  calc
    M^(eP+50) = Real.exp (((eP+50:ℕ):ℝ)*Real.log M) := by
      rw [← Real.log_pow]; exact (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (((ageEven eP M):ℝ)*(1/2)) := by
      rw [Real.exp_le_exp]; unfold ageEven; push_cast
      linarith only [Nat.le_ceil ((2*((eP:ℝ)+50))*Real.log M)]
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half _

theorem ratio_fourth_even (hm : 512 ≤ M) (hs : 0 < s) (h : M^(eP+50)*s ≤ r) :
    M^(eP+60)*(4*s)^4 ≤ r^4/2 := by
  have hM : 1 ≤ M := by linarith
  rw [mul_pow,←mul_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ = M^(eP+60)*512*s^4 := by ring
    _ ≤ M^(eP+60)*M*s^4 := by gcongr
    _ ≤ (M^(eP+50)*s)^4 := by
      rw [← pow_succ,mul_pow,←pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega)) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h 4

theorem exp_dominate_even (Z : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {s : ℝ}, 0 < s → s ≤ 1 → Real.exp (-3*M) ≤ s →
      (cells s:ℝ)^4*(((2*paint M+1)^4:ℕ)*Real.exp (-(M^(eP+60))*(1/M^(eP+50)))) ≤
        Real.exp (-10*(Z*M)) := by
  filter_upwards [exp_dominate Z,eventually_gt_atTop (0:ℝ)] with M hh hm s hs hs' ht
  rw [show -(M^(eP+60))*(1/M^(eP+50)) = -(M^60)*(1/M^50) by
    rw [pow_add M eP 60,pow_add M eP 50]
    field_simp;ring]
  exact hh hs hs' ht

end Critical.Shield.Spatial.Quartic
