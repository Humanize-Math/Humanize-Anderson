import PaperAlignment.PowerConvex
import PaperAlignment.PowerThreshold
import PaperAlignment.PowerRemainder


noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenRecourseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenRecourseProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
open Moment Powers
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

theorem recurseEven (o : Optic (Space Ω) β) (q : Plan β) (C ξ : ℝ)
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
      PricesEven eP o t n (ageEven eP M)
        (pairedPayment o a W₀ j t (gate16 M D σ) (gate16 M D (capEven eP)) ξ z)
        (priceFactor o q ξ*gate16 M D σ) (M^(-(eP+2:ℝ)-σ/2)) →
      Growth (bare o hG v t) (extra o a j t z v) n b H →
      massP (order eP) (reads hG v t n) ≤ M^χ*(Real.exp t)^4 := by
  have hgain := gainCost_pos eP
  have htoll := tollEven_pos eP
  have hage := ageScale_pos eP
  let ρ := χ/(24*gainCost eP)
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨B,C₁,hB,hC,hb⟩ := resolved_boundsEven eP o q C ξ W₀
  let T := volumeFee o.ξ o.hi
  let R := initialFeeEven eP o C
  let P₀ := priceFactor o q ξ
  obtain ⟨σ,hσ,hσ',hgate⟩ := choose_lowEven eP hρ D P₀ C₁ T
  let b₀ := min (min ρ (χ/(4*tollEven eP))) (σ/(4*tollEven eP))
  have hu : 0 < b₀ := by unfold b₀; positivity
  have ha : b₀ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hc : tollEven eP*b₀ ≤ χ/4 := by
    have hh : b₀ ≤ χ/(4*tollEven eP) := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  have hd : 4*tollEven eP*b₀ ≤ σ := by
    have hh : b₀ ≤ σ/(4*tollEven eP) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  refine ⟨σ,b₀/(2*ageScale eP),hσ,hσ',by positivity,fun H => ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ageEven_window eP hu H,
    scaleEven_small eP hu (Real.exp P₀) B C₁ T R,budget_restEven eP hu hd hσ',
    gate16_range hD hσ,gate16_range hD (capEven_pos eP),
    stepEven_small eP (half_pos q.beta) hρ,price_endEven eP hχ hρ le_rfl]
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
  refine hu₃.finishEven (by positivity) hq ?_ (by positivity) hi.1 (hi.2 t ht')
  have hf' := hf hu₃.loss hle hc'
  have hg' := absorb_gateEven eP hm hD hσ hgate
  have hi' : (b₀*(Real.log M/M))^(eP+2)/2 ≤ (ρ*(Real.log M/M))^(eP+2)/2 := by gcongr
  exact (add_le_add (hf'.trans hi') hg').trans_eq (add_halves _)

end Critical.Shield.Spatial.Quartic


