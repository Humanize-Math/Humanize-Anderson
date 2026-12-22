import Critical.AnnulusPowerHorizon

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highRecourseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




theorem recurse16 (o : Optic (Space Ω) β) (q : Plan β) (C ξ : ℝ)
    (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {D χ : ℝ} (hD : 0 < D) (hχ : 0 < χ) :
    ∃ σ b : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < b ∧ ∀ H : ℝ,
      ∀ᶠ M : ℝ in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {j n : ℕ} {t : ℝ} {G : KineticMatrix}
      {hG : matrixCube G (1/8)} {z : Space Ω},
      Channel a W₀ j (Real.exp t) M hG → ∀ v : UnitTorusDomain,
      loss q (ticks a) ≤ 1/2 → leak q (ticks a) ≤ 1 → leak q (ticks a) ≤ M^(-(1:ℝ)) →
      ‖v.val‖ ≤ C*Real.exp t^2 → ‖(a.pre j).A z v‖ ≤ C →
      (∀ i ≤ n, a.τ ≤ stage t i) → t ≤ -(β/2)*M → (n:ℝ) ≤ 3*M →
      Prices16 o t n (age16 M)
        (pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D 10) ξ z)
        (priceFactor o q ξ*gate16 M D σ) (M^(-8-σ/2)) →
      Growth (bare o hG v t) (extra o a j t z v) n b H →
      mass16 (reads hG v t n) ≤ M^χ*(Real.exp t)^4 := by
  let ρ := χ/(24*10^64)
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨B,C₁,hB,hC,hb⟩ := resolved_bounds16 o q C ξ W₀
  let T := volumeFee o.ξ o.hi
  let R := initialFee16 o C
  let P₀ := priceFactor o q ξ
  obtain ⟨σ,hσ,hσ',hgate⟩ := choose_low16 hρ D P₀ C₁ T
  let b₀ := min (min ρ (χ/256)) (σ/256)
  have hu : 0 < b₀ := by unfold b₀; positivity
  have ha : b₀ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hc : 33*b₀ ≤ χ/4 := by
    have hh : b₀ ≤ χ/256 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh,hχ]
  have hd : 256*b₀ ≤ σ := by linarith only [show b₀ ≤ σ/256 from min_le_right _ _]
  refine ⟨σ,b₀/250,hσ,hσ',by positivity,fun H => ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),age16_window hu H,
    scale16_small hu (Real.exp P₀) B C₁ T R,budget_rest16 hu hd hσ',
    gate16_range hD hσ,gate16_range hD (by norm_num : (0:ℝ) < 10),
    step16_small (half_pos q.beta) hρ,price_end16 hχ hρ le_rfl]
    with M hm hw hc' hf hl₁ hl₂ hi hx
  have hp := zero_lt_one.trans_le hm
  have hlog := Real.log_nonneg hm
  have hh : 1 ≤ M^b₀ := Real.one_le_rpow hm hu.le
  intro m a j n t G hG z h v hl hl' hle hv hs ht ht' hn hq hg
  have hu₁ := hb h v hl hl' hv hs ht hl₁.1 hl₁.2 (by positivity) hh hw.1 hg
  have hu₂ := hb h v hl hl' hv hs ht hl₂.1 hl₂.2 (by positivity) hh hw.1 hg
  have hu₃ := hu₁.merge hu₂
  apply le_trans _ (hx hu₃.scale_nn (hc'.trans
    (Real.rpow_le_rpow_of_exponent_le hm hc)) hn)
  refine hu₃.finish16 (by positivity) hq ?_ (by positivity) hi.1 (hi.2 t ht')
  have hf' := hf hu₃.loss hle hc'
  have hg' := absorb_gate16 hm hD hσ hgate
  have hi' : (b₀*(Real.log M/M))^8/2 ≤ (ρ*(Real.log M/M))^8/2 := by gcongr
  exact (add_le_add (hf'.trans hi') hg').trans_eq (add_halves _)

end Critical.Shield.Spatial.Quartic
