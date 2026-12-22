import Critical.TransitHeatFarTax
import Critical.TransitHeatFarZone
import Critical.TransitHeatFarScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarL1Inst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


open Backheat Room

variable {μ : Measure Y} {T : Y → UnitTorusOperator}

def Rate (v : Input) (A D y : ℝ) :=
  Real.exp (A/32)*(D+Real.exp (-2*A)) / Real.exp (2*y)^3 +
    ‖kinetic v.2.1‖ * Real.exp (y/16)

/-- Integrated kernel estimate. The multiplier can depend on the terminal
sample and is only charged through its sixteenth moment. -/
def Local (μ : Measure Y) (T : Y → UnitTorusOperator) (D : ℝ) :=
  ∀ (g : Y → ℝ), AEStronglyMeasurable g μ → (∀ z, 0 ≤ g z) →
    ∀ {L : ℝ}, 0 ≤ L → eLpNorm g 16 μ ≤ ENNReal.ofReal L →
      Integrable (fun z => g z * sizeKernel a (T z)) μ ∧
        (∫ z, g z * sizeKernel a (T z) ∂μ) ≤ L*D

private theorem rate_budget {A D K : ℝ}
    (hc : K^2*Real.exp (-70*A) ≤ Real.exp (-2*A))
    (hA : 1+2*Real.exp (A/64) ≤ Real.exp (A/32)) (hd : 0 ≤ D) :
    K^2*Real.exp (-70*A)+2*tilePrice 0 A D ≤ Real.exp (A/32)*(D+Real.exp (-2*A)) := by
  have hu : tilePrice 0 A D = Real.exp (A/64)*(D+Real.exp (-2*A)) := by
    unfold tilePrice
    simp only [Prod.snd_zero,Prod.fst_zero,map_zero,norm_zero,zero_add]
  rw [hu]
  linarith only [hc,hd,mul_le_mul_of_nonneg_right hA
    (by positivity : 0 ≤ D+Real.exp (-2*A))]

theorem local_bound [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1) (hk : 0 ≤ K) (hp : PulseWeight 1 K)
    {A D M y : ℝ} (ha : 0 < A) (hv : a.S = Real.exp (2*y)) (hy : y ≤ 0)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (hc : K^2*Real.exp (-70*A) ≤ Real.exp (-2*A))
    (hA : 1+2*Real.exp (A/64) ≤ Real.exp (A/32))
    (hr : M * Real.exp ((9/4)*y)^(15/16:ℝ) *
        (4*(3*A^2*Real.sqrt (Real.exp (2*y))))^4 / Real.exp (2*y)^3 ≤ Real.exp (y/16))
    {bad : Set Y} (hb : MeasurableSet bad) (ht : AEStronglyMeasurable T μ)
    (he : Cost (μ.restrict bad) (fun z => ‖T z‖^2) (Real.exp (-70*A)))
    (v : Input)
    (hg : ∀ x : UnitTorus × UnitTorus,
      District (μ.restrict badᶜ) (fun z => power a (T z) x)
        (dist x.1 x.2 ≤ 3*A^2*Real.sqrt a.S) (tilePrice 0 A D) (M*‖kinetic v.2.1‖)
          (Real.exp ((9/4)*y))) :
    Local a μ T (Rate v A D y) := by
  intro g hgm hgn L hl hf
  let R := 3*A^2*Real.sqrt a.S
  let H := L*(M*‖kinetic v.2.1‖)*Real.exp ((9/4)*y)^(15/16:ℝ)
  let Z := L*(K^2*Real.exp (-70*A)+2*tilePrice 0 A D)
  have hs : a.S ≤ 1 := by rw [hv,Real.exp_le_one_iff]; linarith
  have he' (x : UnitTorus × UnitTorus) :
      Integrable (fun z => g z * Backheat.reading a (T z) x) μ ∧
      (∫ z, g z * Backheat.reading a (T z) x ∂μ) ≤ Z + if dist x.1 x.2 ≤ R then H else 0 := by
    have hu := split_local a hμ hk hp hs (Real.exp_pos _).le (by unfold tilePrice; positivity)
      (by positivity) hb ht he x (hg x) hgm hgn hl hf
    exact hu
  have ha₀ := a.positive
  obtain ⟨hi,hj⟩ := reading_zone a ht hgm hgn
    (show 0 < R by unfold R; positivity) (show 0 ≤ H by unfold H; positivity) he'
  refine ⟨hi,hj.trans ?_⟩
  unfold Rate H R Z
  rw [hv,add_div,mul_add L (_/_)]
  apply add_le_add
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rate_budget hc hA hd) hl) (by positivity)
  have hb' := mul_le_mul_of_nonneg_left hr (show 0 ≤ L*‖kinetic v.2.1‖ by positivity)
  exact le_trans (le_of_eq (by ring)) (hb'.trans_eq (by ring))


end Gauge.Shot
end Critical.Shield.Method.Vary
