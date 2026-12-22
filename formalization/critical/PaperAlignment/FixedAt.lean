import PaperAlignment.FixedAverage
import PaperAlignment.FixedCentered

/-! A scalar covariance and the low-mode expectations, computed using
the full physical tangent of the fixed-screen resolvent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

variable (hmatrix : ∀ᶠ u in 𝓝 w, Allows β u x₀)
variable {ε : ℝ}

structure AtReference (hx₀ : Allows β w x₀) (v : Input) (ε : ℝ) : Prop where
  field : ∀ k, lowProbe k →
    |∫ z in h.safe (g.grid.firstFace (-N/100)), p.testActual h hx₀ v k z ∂ν₀| ≤ ε
  mixed : |∫ z in h.safe (g.grid.firstFace (-N/100)),
    p.atCentered x₀ w z * p.testActual h hx₀ v 0 z ∂ν₀| ≤ ε

include b hmatrix in
theorem fixed_screen_means (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hk : lowProbe k)
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs : p.AtReference h hx₀ v ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      |(∫ z, p.atMatrix x₀ k (w+t • v) z ∂ν₀) -
        (∫ z, p.atMatrix x₀ k w z ∂ν₀)| ≤ (ε+4*Real.exp (-A))*t := by
  have hh := p.fixed_screen_average h b hx₀ hmatrix ha hw hv hk (F:=fun _ => 1) measurable_const
    (fun z => (abs_one (α:=ℝ)).le.trans (one_le_pow₀ b.account.one)) hr
  simp only [one_mul] at hh
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  filter_upwards [hh,(ht.eventually (hw.and hmatrix)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hu hi hn
  have ht' : 0 < t := hn
  have he : |∫ z, p.testSecant x₀ w v k t z ∂ν₀| ≤ ε+4*Real.exp (-A) := by
    linarith only [abs_sub_abs_le_abs_sub (∫ z, p.testSecant x₀ w v k t z ∂ν₀)
      (∫ z in h.safe (g.grid.firstFace (-N/100)), p.testActual h hx₀ v k z ∂ν₀),hu,hs.field k hk]
  have hx := (p.atMatrix_lp hi.1 hi.2 k).integrable (by norm_num)
  have hy := (p.atMatrix_lp h hx₀ k).integrable (by norm_num)
  simp only [testSecant,integral_div,integral_sub hx hy,abs_div,
    abs_of_pos ht',div_le_iff₀ ht'] at he
  exact he

include b hmatrix in
theorem fixed_screen_mixed (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A))
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs : p.AtReference h hx₀ v ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      |∫ z, p.atCentered x₀ w z*p.testSecant x₀ w v 0 t z ∂ν₀| ≤ ε+4*Real.exp (-A) := by
  filter_upwards [p.fixed_screen_average h b hx₀ hmatrix ha hw hv (k:=0) (Or.inl rfl)
    (p.fixed_screen_centered_meas h hx₀) (p.fixed_screen_centered_bound h b hx₀ ha) hr] with t hu
  linarith only [abs_sub_abs_le_abs_sub (∫ z, p.atCentered x₀ w z*p.testSecant x₀ w v 0 t z ∂ν₀)
    (∫ z in h.safe (g.grid.firstFace (-N/100)), p.atCentered x₀ w z *
      p.testActual h hx₀ v 0 z ∂ν₀),hu,hs.mixed]

end Shot
end Gauge
end Critical.Shield.Method.Vary
