import Critical.AnnulusPowerChannels

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {o : Optic Z β} {H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}

namespace Bounds16
variable (h : Bounds16 o F U E p t n k A B C R L δ)
local notation "T₀" => volumeFee o.ξ o.hi
local notation "D₀" => cum16 A B C (T₀) R L k
local notation "W₀" => Real.exp t
include h


theorem scale_nn : 0 ≤ D₀ :=
  cum16_nn _ _ _ h.error h.smooth (volumeFee_pos _ _).le h.first

theorem scale_first : R ≤ D₀ := by
  have ha := one_le_pow₀ h.limit (n:=16)
  have hl := one_le_pow₀ (one_le_mul_of_one_le_of_one_le h.cap
    (by simp : (1:ℝ) ≤ k+1)) (n:=16)
  have hv := (volumeFee_pos o.ξ o.hi).le
  have hc : 0 ≤ 2*B+C*T₀*R+C :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) h.error)
      (mul_nonneg (mul_nonneg h.smooth hv) h.first)) h.smooth
  conv_lhs => rw [←one_mul R,←mul_one (1*R)]
  exact mul_le_mul (mul_le_mul
    (one_le_mul_of_one_le_of_one_le (by norm_num) ha) (le_add_of_nonneg_left hc)
    h.first (by positivity)) hl zero_le_one
    (fee16_nn A h.error h.smooth hv h.first)

theorem early_mass (hi : i ≤ k+2) (hj : i ≤ n)
    (hd : (D₀)*δ^16 ≤ 1/2) :
    mass16 (F i) ≤ 2*(D₀)*W₀^4 := by
  have hn := h.scale_nn
  by_cases hh : i ≤ 2
  · have hm : R ≤ 2*D₀ := by linarith only [hn,h.scale_first]
    exact (h.monotone hh).trans (h.start.trans (mul_le_mul_of_nonneg_right hm (by positivity)))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hs := h.first_estimate (i:=j) (by omega) (by omega) hj
  rw [base16,add_zero] at hs
  have h₁ := mul_le_mul_of_nonneg_right hd (mass16_nn (F (j+1)))
  linarith only [hs,h₁]

end Bounds16

end Critical.Shield.Spatial.Quartic
