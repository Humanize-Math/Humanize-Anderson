import Critical.SpatialRestartFourthOutlayExp
import Critical.SpatialRestartFourthLeakRate
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticRegimeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}


variable {H σ : ℝ}

structure Regime (q : Plan β) (ε σ D H C B M : ℝ) : Prop where
  lossSmall : loss q (⌊M⌋₊:ℝ) ≤ 1/2
  leakSmall : leak q (⌊M⌋₊:ℝ) ≤ 1
  threshold : M^(-1/2+σ) ≤ 1
  bound : 33000000*M^(-1+8*σ) ≤ 1/2
  depth : Real.exp (σ/(2*D)*(⌈D*Real.log M⌉₊:ℝ)+H) ≤ M^σ
  exponent : 1 ≤ M^σ
  small : 1 ≤ M
  heat : ∀ {t : ℝ}, t ≤ -(β/2)*M → 3*Real.exp t^2 ≤ M^(-1+8*σ)
  rate : toll C (M^σ) ⌈D*Real.log M⌉₊ *
    (leak q (⌊M⌋₊:ℝ)^4+M^(-2+5*σ)) ≤ (M^(-1+8*σ))^2
  total : ∀ n : ℕ, (n:ℝ) ≤ 3*M →
    B * (⌈3*M⌉₊:ℝ)^4 * (1+outlayFee (toll C (M^σ) ⌈D*Real.log M⌉₊)
      (M^(-1+8*σ)) n) ≤ Real.exp (M^ε)

theorem regime (q : Plan β) (hσ : 0 < σ) (hu : σ ≤ 1/100)
    (he : 8*σ < ε) (hD : 1 ≤ D) (H : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∀ᶠ M : ℝ in atTop, Regime q ε σ D H C B M := by
  have hm := (tendsto_rpow_neg_atTop (by linarith : 0 < 1-8*σ)).const_mul 33000000
  rw [mul_zero] at hm
  filter_upwards [eventually_ge_atTop (132000000:ℝ),eventually_ge_atTop B,
    (tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (max 2 C)),
    heat_price (half_pos q.beta) hσ,log_depth hσ hD H,leak_rate q,absorb hσ he,
    hm.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with M hM hB' h₁ h₂ h₃ h₄ h₅ h₆
  have hs : 1 ≤ M := by linarith
  obtain ⟨hl,hc⟩ := max_le_iff.mp h₁
  have hf := toll_bound hs hc h₃.1
  refine ⟨h₄.1,h₄.2.2,?_,?_,h₃.2,by linarith,hs,h₂,
    growth_budget hs hσ hl (leak_nn _ _) h₄.2.1 hf,?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)
  · rw [show -1+8*σ = -(1-8*σ) by ring]
    exact h₆
  · intro n hn
    exact micro_limit hM hσ hu (by unfold toll; positivity) hf hn h₅ hB hB'
      (micro_height hs).2.1

end Critical.Shield.Spatial.Quartic
