import Critical.TangentQuarticSpend
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticLayerProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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




open Reset Method.MeanPath

/-- All flags on a single layer are controlled by one exceptional event. -/
theorem one_layer (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (o : Optic (Space Ω) β)
    (hσ : 0 < σ) (Z ξ : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      Real.exp t ≤ 1 → Real.exp (-3*M) ≤ quarterTime t i → ⌈100*Real.log M⌉₊ < i →
      Visits W₀ φ a o M (stepRadius t i) (M^(-1/2+σ)) j →
      ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-10*(Z*M)) ∧ ∀ z ∉ E,
      ∃ Q : UnitTorus → ℝ, Integrable Q ν ∧
        (∀ x, payment o a W₀ j t (M^(-1/2+σ)) ξ z i x ^4 ≤ Q x) ∧
        ∀ y, (∫ x, Q x * window (slope o t (i-⌈100*Real.log M⌉₊)) x y) ≤
          M^(-2+5*σ) * (stepRadius t (i-⌈100*Real.log M⌉₊))^4 := by
  obtain ⟨G₁,hG,hg⟩ := window_L1 o.hi
  filter_upwards [eventually_ge_atTop (512:ℝ),exp_dominate Z,
    budget hσ hG (priceFactor o q ξ) o.ξ] with M hm hx hk
  intro a t i j ht hl hi hv
  obtain ⟨h₀,hv⟩ := hv
  let s := stepRadius t i
  let r := stepRadius t (i-⌈100*Real.log M⌉₊)
  have hs : 0 < s := step_pos t i
  have hr : 0 < r := step_pos t _
  have hM : 0 < M := by linarith
  obtain ⟨_,hs',hu⟩ := age hl ht
  obtain ⟨hn,hs₀,hb,_,hc⟩ := cover_bounds hm hs hu hs'
  obtain ⟨hsr,hr'⟩ := ratio_large (by linarith : 1 ≤ M) hi t
  obtain ⟨f,hf,hf'⟩ := partition_cells hn
  have hu' (x : UnitTorus) := (hf' x).trans hs₀
  choose E h₁ h₂ h₃ using fun i => hv (unitScreeningGridCentre (cells s) i)
  obtain ⟨c,hc'⟩ := grid_flags hn E h₁ h₀ hb
  obtain ⟨R,hR,hp,h⟩ := weighted_everywhere hf hs hu' o.hi hsr E
    (fun i => reads_measurable (h₁ i)) h₂ (by positivity) c hc'
    (by positivity : 0 ≤ M^60) (ratio_fourth hm hs hr') (1/M^50) (hg hr)
  refine ⟨R,hR,hp.trans (hx hs hu hs'),fun z hz => ?_⟩
  exact ⟨_,upper_price hf (fun x he => h₃ (f x) z he x (hu' x)) (hg hr) (h z hz) (hk hc)⟩


end Critical.Shield.Spatial.Quartic
