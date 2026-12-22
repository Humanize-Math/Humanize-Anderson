import PaperAlignment.SecantPhysicalTests
import PaperAlignment.CommonSegmentTested

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantPhysicalFamilyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice

variable {θ S U V : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}

variable {hb : β ≤ 1/100000000} {K₀ : ℝ}
open Meter.Trace.Growth

def PhysicalSecants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B δ ξ : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ C in atTop, ∀ᶠ Q in atTop, ∀ᶠ J in atTop,
    ∀ ε > (0:ℝ), 2*ξ+δ ≤ ε → ∀ᶠ K in atTop, ∃ D > (0:ℝ),
    ∀ θ > (0:ℝ), θ ≤ 1/5000 → ∀ S > (0:ℝ), ∀ V : ℝ,
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
        ‖kinetic p‖ ≤ Tangent.Origin.root N/N → ‖kinetic z‖ ≤ Tangent.Origin.root N/N →
        v.PhysicalStripTests J R T p z N Q K δ C V θ S →
        v.secantError N p z b ≤
          D*N^(-δ)*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) + Real.exp (-(1/400)*N)

theorem physical_secants (hB : 0 < B)
    (hf : SecantFamilies W φ m B hb) (ho : OrbitSecants W φ m B δ ξ) :
    PhysicalSecants W φ m B δ ξ := by
  filter_upwards [hf,ho] with R hR hor
  filter_upwards [hR,hor] with T ⟨K₀,hK₀,hw⟩ hot
  filter_upwards [eventually_ge_atTop K₀,eventually_ge_atTop Tangent.Reading.charge] with C hc hC
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (400*C*(1024/β^2)/1601)]
    with Q hQ hq
  have hp := hw C hc Q hQ (by linarith only [hq])
  filter_upwards [hp,hot] with J ⟨A,hA⟩ hJ ε he hδ
  filter_upwards [hJ ε he hδ (1601*Q) (by positivity)] with K ⟨D,hD,hd⟩
  refine ⟨D,hD,fun θ hθ ht S hS V => ?_⟩
  filter_upwards [hd,hA,secant_grid_windows q.beta hb (hK₀.trans hc) V hθ ht hS,
    eventually_ge_atTop (2:ℝ)] with N h₁ h₂ h₃ hn L v hl hu b p z hx hz h₄ h₅ h₆
  obtain ⟨hl',hu'⟩ := v.site_shot hB hb hl hu
  have h₀ : v.Observation (-N/100) := ⟨hl',hu'⟩
  exact h₁ v hl hu b p z hx hz ((h₂ v hl hu).orbit_profiles (h₃ L hl) hC h₀ hx.1 hz.1 h₄ h₅ h₆)

end Gauge
end Critical.Shield.Method.Vary
