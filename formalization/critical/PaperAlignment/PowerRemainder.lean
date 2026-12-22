import PaperAlignment.PowerConvex
import PaperAlignment.PowerFull


noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenRemainderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenRemainderProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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
def ageScale (eP : ℕ) := 2*((eP:ℝ)+50)
def tollEven (eP : ℕ) := 1+2*(order eP:ℝ)
theorem ageScale_pos : 0 < ageScale eP := by unfold ageScale; positivity
theorem tollEven_pos : 0 < tollEven eP := by unfold tollEven; positivity
theorem ageEven_window {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (H : ℝ) :
    ∀ᶠ M : ℝ in atTop,
    Real.exp (ρ₁/(2*ageScale eP)*ageEven eP M+H) ≤ M^ρ₁ ∧ (ageEven eP M:ℝ)+1 ≤ M^ρ₁ := by
  let c := ageScale eP
  have hc : 0 < c := ageScale_pos eP
  filter_upwards [eventually_ge_atTop (1:ℝ),log_guard16 (half_pos hρ₁),
    (tendsto_rpow_atTop (half_pos hρ₁)).eventually (eventually_ge_atTop (c+2)),
    (Real.tendsto_log_atTop.const_mul_atTop hρ₁).eventually
      (eventually_ge_atTop (2*(ρ₁/(2*c)+H)))] with M hm hl h₁ h₂
  have hp := Real.log_nonneg hm
  have hu : (ageEven eP M : ℝ) ≤ c*Real.log M+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ c*Real.log M)).le
  constructor
  · rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hm),Real.exp_le_exp]
    calc
      _ ≤ ρ₁/(2*c)*(c*Real.log M+1)+H :=
        add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl
      _ = ρ₁*Real.log M/2 + (ρ₁/(2*c)+H) := by field_simp;ring
      _ ≤ Real.log M*ρ₁ := by
        change 2*(ρ₁/(2*c)+H) ≤ ρ₁ * Real.log M at h₂
        linarith only [h₂]
  calc
    _ ≤ (c+2) * M^(ρ₁/2) := by
      linarith only [hu,mul_le_mul_of_nonneg_left hl hc.le,h₁,hc]
    _ ≤ M^(ρ₁/2)*M^(ρ₁/2) := by gcongr
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hm),add_halves]


theorem scaleEven_small {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (A B C T R : ℝ) :
    ∀ᶠ M : ℝ in atTop,
      cumEven eP A B C T R (M^ρ₁) (ageEven eP M) ≤ M^(tollEven eP*ρ₁) := by
  filter_upwards [ageEven_window eP hρ₁ 0,
    (tendsto_rpow_atTop hρ₁).eventually (eventually_ge_atTop (feeEven eP A B C T R)),
    eventually_ge_atTop (1:ℝ)] with M h h₁ hm
  have hp := zero_lt_one.trans_le hm
  unfold cumEven
  calc
    _ ≤ M^ρ₁*(M^ρ₁*(ageEven eP M+1:ℝ))^(order eP) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ M^ρ₁*(M^ρ₁*M^ρ₁)^(order eP) := by have := h.2; gcongr
    _ = _ := by
      rw [← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
      congr 1
      unfold tollEven
      ring

theorem budget_restEven {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hσ : 4*tollEven eP*ρ₁ ≤ σ) (hσ' : σ ≤ 1) :
    ∀ᶠ M : ℝ in atTop, ∀ {δ G : ℝ}, 0 ≤ δ → δ ≤ M^(-(1:ℝ)) → G ≤ M^(tollEven eP*ρ₁) →
      G*(δ^(order eP)+M^(-(eP+2:ℝ)-σ/2)) ≤ (ρ₁*(Real.log M/M))^(eP+2)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.tendsto_log_atTop.const_mul_atTop hρ₁).eventually (eventually_ge_atTop 4)]
    with M hm hl
  have hp := zero_lt_one.trans_le hm
  change 4 ≤ ρ₁ * Real.log M at hl
  have hz : (2:ℝ) ≤ (ρ₁ * Real.log M)^(eP+2)/2 := by
    have := (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : eP+2 ≠ 0)).trans
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hl (eP+2))
    linarith only [this]
  intro δ G hd hd' hg
  have hh : δ^(order eP) ≤ M^(-(eP+2:ℝ)-σ/2) := by
    apply (pow_le_pow_left₀ hd hd' (order eP)).trans
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hm (by unfold order;push_cast;linarith only [hσ',Nat.cast_nonneg (α:=ℝ) eP])
  calc
    _ ≤ M^(tollEven eP*ρ₁)*(M^(-(eP+2:ℝ)-σ/2)+M^(-(eP+2:ℝ)-σ/2)) := by gcongr
    _ = 2*M^(tollEven eP*ρ₁+(-(eP+2:ℝ)-σ/2)) := by rw [Real.rpow_add hp];ring
    _ ≤ 2*M^(-(eP+2:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm
        (by linarith only [hσ,mul_pos (tollEven_pos eP) hρ₁])) (by norm_num)
    _ ≤ ((ρ₁*Real.log M)^(eP+2)/2)*M^(-(eP+2:ℝ)) := by gcongr
    _ = _ := by rw [Real.rpow_neg hp.le,show (eP+2:ℝ) = ((eP+2:ℕ):ℝ) by simp,Real.rpow_natCast,←mul_div_assoc ρ₁,div_pow]; ring

end Critical.Shield.Spatial.Quartic


