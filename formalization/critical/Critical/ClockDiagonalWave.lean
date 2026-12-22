import Critical.ClockDiagonalLaw
import Critical.MeterTrack

/-! A secant of the inverse on a frozen domain vector controls its Fourier entry. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalWaveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))



open LinearFlow.Meter
namespace Wave
variable {θ a : ℕ → ℝ} {S : ℕ → Operator} {F : UnitTorusDomain}
    {X : ℕ → UnitTorusL2} {e D : UnitTorusL2} {r₀ H : ℝ}

theorem secant (ht : Tendsto θ atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, θ n ≠ 0)
    (hx : Tendsto X atTop (𝓝 D)) (hh : ∀ᶠ n in atTop, ‖S n‖ ≤ H)
    (hs : ∀ᶠ n in atTop, Symmetric (S n))
    (hf : ∀ᶠ n in atTop, S n (e+(θ n:ℂ) • X n) = F) :
    Tendsto (fun n => (LinearFlow.Meter.entry e (S n)-(⟪e,(F:UnitTorusL2)⟫_ℂ).re)/θ n)
      atTop (𝓝 (-(⟪D,(F:UnitTorusL2)⟫_ℂ).re)) := by
  have ht' : Tendsto (fun n => (θ n:ℂ) • X n) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).smul hx
  have h₀ : Tendsto (fun n => S n e) atTop (𝓝 (F:UnitTorusL2)) := by
    have hu := ht'.norm.const_mul H
    rw [norm_zero,mul_zero] at hu
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hu)
    filter_upwards [hh,hf] with n hh hf
    rw [← hf,map_add,sub_add_cancel_left,norm_neg]
    exact ((S n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  refine ((Complex.continuous_re.continuousAt.tendsto.comp (hx.inner h₀)).neg).congr' ?_
  filter_upwards [hn,hs,hf] with n hn hs hf
  change -(⟪X n,S n e⟫_ℂ).re = ((⟪e,S n e⟫_ℂ).re-(⟪e,(F:UnitTorusL2)⟫_ℂ).re)/θ n
  have he : (⟪e,S n (X n)⟫_ℂ).re = (⟪X n,S n e⟫_ℂ).re := by
    rw [← hs,← inner_conj_symm,Complex.conj_re]
  rw [← hf,map_add,map_smul,inner_add_right,inner_smul_right,
    Complex.add_re,Complex.re_ofReal_mul,he]
  field_simp
  ring

theorem difference {Q : ℕ → Operator} {X' : ℕ → UnitTorusL2} {D' : UnitTorusL2}
    (ht : Tendsto θ atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, θ n ≠ 0)
    (ha : Tendsto a atTop (𝓝 r₀))
    (hx : Tendsto X atTop (𝓝 D)) (hx' : Tendsto X' atTop (𝓝 D'))
    (hh : ∀ᶠ n in atTop, ‖S n‖ ≤ H) (hh' : ∀ᶠ n in atTop, ‖Q n‖ ≤ 2*H)
    (hs : ∀ᶠ n in atTop, Symmetric (S n)) (hs' : ∀ᶠ n in atTop, Symmetric (Q n))
    (hf : ∀ᶠ n in atTop, S n (e+(θ n:ℂ) • (X n+X' n)) = F)
    (hf' : ∀ᶠ n in atTop, Q n (e+(θ n:ℂ) • X' n) = F) :
    Tendsto (fun n => (diagonal e (a n) (S n) - diagonal e (a n) (Q n))/θ n)
      atTop (𝓝 (-(r₀^2)*(⟪D,(F:UnitTorusL2)⟫_ℂ).re)) := by
  have h₁ := secant ht hn (hx.add hx') hh hs hf
  have h₂ := secant ht hn hx' hh' hs' hf'
  have hu := (ha.pow 2).mul (h₁.sub h₂)
  rw [inner_add_left,Complex.add_re,show r₀^2*(-((⟪D,(F:UnitTorusL2)⟫_ℂ).re+
      (⟪D',(F:UnitTorusL2)⟫_ℂ).re) - -(⟪D',(F:UnitTorusL2)⟫_ℂ).re) =
      -(r₀^2)*(⟪D,(F:UnitTorusL2)⟫_ℂ).re by ring] at hu
  refine hu.congr' (.of_forall fun n => ?_)
  dsimp only [LinearFlow.Meter.diagonal]
  ring

end Wave
end Gauge
end Critical.Shield.Method.Vary
