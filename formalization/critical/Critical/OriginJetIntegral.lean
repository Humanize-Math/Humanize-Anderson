import Critical.OriginJetResponse

/-! Average the pathwise length derivative without replacing its
conditioning set by a probability measure. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originWaveAverageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc
open Outer Outer.Modulation RollingNoise.Six Room
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
variable (d : JetSplit φ)
local notation "v₀" => lengthMove
open TwoLoop.Return.Difference

theorem length_price (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ}
    (hj : s.grid.firstFace y < s.grid.k) (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (c₀).S = σ^2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hu' : Paid (ν₁) (p.shortWave h d.up k) R)
    (hd' : Paid (ν₁) (p.shortWave h d.down k) R)
    (h₁ : Paid (ν₁) (h.jetBill d.up σ (k₀)) R)
    (h₂ : Paid (ν₁) (h.jetBill d.down σ (k₀)) R) :
    Paid (ν₁) (fun z => p.lengthResidual h (-k) z - 2*p.lengthResidual h 0 z +
      p.lengthResidual h k z) (2*(d.a+d.b)*R) := by
  let S := h.safe (k₀)
  let Y := S.indicator (fun z => (deltaC (p.insertionAt h v₀) k z).re)
  have he : Paid (ν₁) Y (d.a*R+d.b*R) := by
    refine ((h₁.mul d.positive.le).add (h₂.mul d.positive'.le)).mono ?_
    filter_upwards [h.mask_total hw v₀ hj p.arc hs hu hπ ht k hk,
      h.derivative_charge d hi (k₀) σ] with z hz hq
    by_cases hS : z ∈ S
    · have hcost : ‖deltaC (p.insertionAt h v₀) k z‖ ≤ _ := hz (h.safe_good hS)
      unfold Y
      rw [indicator_of_mem hS]
      exact ((Complex.abs_re_le_norm _).trans (hcost.trans hq)).trans (le_abs_self _)
    · rw [show Y z = 0 from indicator_of_not_mem hS _,abs_zero]
      exact abs_nonneg _
  rw [show 2*(d.a+d.b)*R = (d.a*R+d.b*R)+(d.a*R+d.b*R) by ring]
  refine (((hu'.mul d.positive.le).sub (hd'.mul d.positive'.le)).sub he).mono ?_
  filter_upwards [h.derivative_eq d hi] with z hz
  rw [p.length_split h d z hz]

theorem length_forward (σ g : ℝ) :
    forward σ g (1,0,0,0) = v₀ := by simp [forward,lengthMove]

theorem length_integral (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) (σ : ℝ) (k : I) :
    Integrable (p.lengthResidual h k) ν₀ ∧
    (∫ z, p.lengthResidual h k z ∂ν₀) =
      p.spectrum h hw σ (1,0,0,0) k -
      w.2.1.2.1^2 * mode φ h.data.i.ε (c₀).S h.data.G 1 0 k := by
  obtain ⟨hl,hu⟩ := p.quadratic_mean h hi hm lengthMove k
  have hr := (integrable_indicator_iff (h.safe_meas p.bound)).mpr
    (p.response_int h hw lengthMove k)
  refine ⟨hr.sub hl,?_⟩
  unfold lengthResidual
  rw [integral_sub hr hl,integral_indicator (h.safe_meas p.bound),
    p.spectrum_expansion,length_forward,hu]
  simp [lengthMove]

theorem length_mean (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hi : Real.exp (-(A+2)) < h.data.i.ε)
    (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0) (σ : ℝ) (k : I)
    (ht : Paid (ν₁) (fun z => p.lengthResidual h (-k) z - 2*p.lengthResidual h 0 z +
      p.lengthResidual h k z) R) :
    let F (k) := p.spectrum h hw σ (1,0,0,0) k -
      w.2.1.2.1^2 * mode φ h.data.i.ε (c₀).S h.data.G 1 0 k
    |2*F 0-F k-F (-k)| ≤ R := by
  intro F
  have he (k) := p.length_integral h hw hi hm σ k
  have hv := ht.integral
  have hi' : Integrable (fun z => p.lengthResidual h (-k) z - 2*p.lengthResidual h 0 z) ν₀ :=
    (he (-k)).1.sub ((he 0).1.const_mul 2)
  rw [integral_add hi' (he k).1,
    integral_sub (he (-k)).1 ((he 0).1.const_mul 2),integral_const_mul,
    (he (-k)).2,(he 0).2,(he k).2] at hv
  change |F (-k)-2*F 0+F k| ≤ R at hv
  rwa [show 2*F 0-F k-F (-k) = -(F (-k)-2*F 0+F k) by ring,abs_neg]

end Shot
end Gauge
end Critical.Shield.Method.Vary
