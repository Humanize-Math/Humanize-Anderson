import Critical.AnnulusPowerFull

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moderatePriceRemainderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderatePriceRemainderProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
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

def age16 (M : ℝ) := ⌈100*Real.log M⌉₊

theorem age16_window {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (H : ℝ) :
    ∀ᶠ M : ℝ in atTop,
    Real.exp (ρ₁/250*age16 M+H) ≤ M^ρ₁ ∧ (age16 M:ℝ)+1 ≤ M^ρ₁ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),log_guard16 (half_pos hρ₁),
    (tendsto_rpow_atTop (half_pos hρ₁)).eventually (eventually_ge_atTop 102),
    (Real.tendsto_log_atTop.const_mul_atTop hρ₁).eventually
      (eventually_ge_atTop (2*(ρ₁+H)))] with M hm hl h₁ h₂
  have hp := Real.log_nonneg hm
  have hu : (age16 M : ℝ) ≤ 100*Real.log M+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  constructor
  · rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hm),Real.exp_le_exp]
    calc
      _ ≤ ρ₁/250*(100*Real.log M+1)+H := by gcongr
      _ ≤ Real.log M*ρ₁ := by
        change 2*(ρ₁+H) ≤ ρ₁ * Real.log M at h₂
        linarith only [mul_nonneg hp hρ₁.le,h₂,hρ₁]
  calc
    _ ≤ 102 * M^(ρ₁/2) := by linarith only [hu,hl,h₁]
    _ ≤ M^(ρ₁/2)*M^(ρ₁/2) := by gcongr
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hm),add_halves]

theorem scale16_small {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (A B C T R : ℝ) :
    ∀ᶠ M : ℝ in atTop,
      cum16 A B C T R (M^ρ₁) (age16 M) ≤ M^(33*ρ₁) := by
  filter_upwards [age16_window hρ₁ 0,
    (tendsto_rpow_atTop hρ₁).eventually (eventually_ge_atTop (fee16 A B C T R)),
    eventually_ge_atTop (1:ℝ)] with M h h₁ hm
  have hp := zero_lt_one.trans_le hm
  unfold cum16
  calc
    _ ≤ M^ρ₁*(M^ρ₁*(age16 M+1:ℝ))^16 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ M^ρ₁*(M^ρ₁*M^ρ₁)^16 := by have := h.2; gcongr
    _ = _ := by
      rw [← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
      congr 1
      push_cast
      ring

theorem budget_rest16 {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hσ : 256*ρ₁ ≤ σ) (hσ' : σ ≤ 1) :
    ∀ᶠ M : ℝ in atTop, ∀ {δ G : ℝ}, 0 ≤ δ → δ ≤ M^(-(1:ℝ)) → G ≤ M^(33*ρ₁) →
      G*(δ^16+M^(-8-σ/2)) ≤ (ρ₁*(Real.log M/M))^8/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.tendsto_log_atTop.const_mul_atTop hρ₁).eventually (eventually_ge_atTop 4)]
    with M hm hl
  have hp := zero_lt_one.trans_le hm
  change 4 ≤ ρ₁ * Real.log M at hl
  have hz : (2:ℝ) ≤ (ρ₁ * Real.log M)^8/2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hl 8
    linarith only [this]
  intro δ G hd hd' hg
  have hh : δ^16 ≤ M^(-8-σ/2) := by
    apply (pow_le_pow_left₀ hd hd' 16).trans
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num; linarith)
  calc
    _ ≤ M^(33*ρ₁)*(M^(-8-σ/2)+M^(-8-σ/2)) := by gcongr
    _ = 2*M^(33*ρ₁+(-8-σ/2)) := by rw [Real.rpow_add hp];ring
    _ ≤ 2*M^(-(8:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm
        (by linarith only [hσ,hρ₁])) (by norm_num)
    _ ≤ ((ρ₁*Real.log M)^8/2)*M^(-(8:ℝ)) := by gcongr
    _ = _ := by rw [Real.rpow_neg hp.le,show M^(8:ℝ) = M^(8:ℕ) by exact_mod_cast Real.rpow_natCast M 8]; ring

end Critical.Shield.Spatial.Quartic
