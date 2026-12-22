import Critical.OriginPhysical
import Critical.OriginColumns

/-! Initial mode estimates at a physical center. The constant Fourier
coefficient is identified separately from the ten kinetic readings. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originPlateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Return

namespace Gauge


open TwoLoop.Return.Difference in
theorem mode_zero {ε τ : ℝ} {Q : KineticMatrix} (h : ModesAt φ ε τ Q g b) :
    mode φ ε τ Q g b 0 = g^2*jetI φ ε τ Q + b*sumI φ ε τ Q := by
  have hx : HasSum (TwoLoop.Return.first φ ε τ Q) (shifted φ ε τ Q 0) := by
    refine (h.value 0).congr_fun ?_
    intro k
    simp only [TwoLoop.Return.first,add_zero,mul_comm]
  have hy : HasSum (fun k => g^2*TwoLoop.Return.firstJet φ ε τ Q k)
      (mode φ ε τ Q g b 0 - b*shifted φ ε τ Q 0) := by
    refine ((h.jet 0).sub (hx.mul_left b)).congr_fun ?_
    intro k
    simp only [TwoLoop.Return.first,TwoLoop.Return.firstJet,add_zero,covarianceJet]
    ring
  have hz := hy.tsum_eq
  rw [tsum_mul_left] at hz
  rw [jetI,sumI,hz,hx.tsum_eq]
  ring

def initialMode (φ : UnitTorusMollifier) (w : Input) (N A θ b : ℝ) :=
  Difference.mode φ (Real.exp w.1) (Tangent.Radii.radius N A θ 0 ^ 2)
    (G w.2.1) w.2.1.2.1 b

/-- Fix the original microscopic time, no change of the heat radius. -/
def ModeWindow (φ : UnitTorusMollifier) (C N : ℝ) : Prop :=
  ∀ {A θ L g b : ℝ} {Q : KineticMatrix}, Fit N A θ → A ≤ L → L ≤ A+1 →
    0 < g → g^2*N ≤ 64 → matrixCube Q (2/Real.sqrt N) → |b| ≤ (2+C)*(g^2)^2 →
    let ε := Real.exp (-L)
    let τ := Tangent.Radii.radius N A θ 0 ^ 2
    Difference.ModesAt φ ε τ Q g b ∧
      ShortTests (Difference.mode φ ε τ Q g b) (N^(1/2000:ℝ)/2*g^2*N^(-1/50:ℝ))

theorem mode_window (φ : UnitTorusMollifier) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ModeWindow φ C N := by
  obtain ⟨K,hK,h⟩ := kinetic_modes φ hc
  filter_upwards [h,(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2000)).eventually
    (eventually_ge_atTop (2*K))] with N hN hn
  intro A θ L g b Q p hl hu hg hq hQ hb
  have hh := hN p hl hu hg hq hQ hb
  have he : Real.exp (-L)*stretch N A θ L = Tangent.Radii.radius N A θ 0 := by
    rw [stretch,mul_div_cancel₀ _ (Real.exp_pos _).ne']
  dsimp only at hh ⊢
  rw [he] at hh
  refine ⟨hh.1,fun k hk => (hh.2.1 k hk).trans ?_⟩
  have hp := zero_lt_one.trans p.positive
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _)) (by positivity)

theorem Plate.modes (h : w ∈ Plate β J A) (hv : ModeWindow φ C N)
    (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) :
    let τ := Tangent.Radii.radius N A θ 0 ^ 2
    let x := w.2.1
    Difference.ModesAt φ (Real.exp w.1) τ (G x) x.2.1 b ∧
      ShortTests (initialMode φ w N A θ b) (N^(1/2000:ℝ)/2*x.2.1^2*N^(-1/50:ℝ)) ∧
      ∀ a, τ*initialMode φ w N A θ b 0-a = (initialTerms φ w N A θ).drift x.2.1 a b := by
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl,hh⟩ := Plate.limits h (hn.le.trans p.low)
  have he := p.low.trans hl
  have hG : matrixCube (G w.2.1) (2/Real.sqrt N) := by
    apply Trajectory.Body.cube
    exact h.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
      (Real.sqrt_le_sqrt he)).trans (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)))
  have ht := hv p hl hh hg hq hG hb
  dsimp only at ht ⊢
  rw [neg_neg] at ht
  refine ⟨ht.1,ht.2,?_⟩
  intro a
  have hy : Real.exp w.1 * (stretch N A θ (-w.1)) = Tangent.Radii.radius N A θ 0 := by
    rw [stretch,neg_neg,mul_div_cancel₀ _ (Real.exp_pos _).ne']
  simp only [initialMode,mode_zero ht.1,initialTerms,Terms.drift,contractions,neg_neg,hy]
  ring

end Gauge
end Critical.Shield.Method.Vary
