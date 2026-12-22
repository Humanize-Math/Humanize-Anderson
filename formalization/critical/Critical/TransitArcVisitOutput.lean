import Critical.TransitArcVisitPrice
import Critical.TransitArcVisitBlend

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitRateLinkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


variable {a₀ : State} {c : ℝ}



/-- The selected velocity may be a convex combination of directions
transported by distinct Gaussian motions. -/
def Station.hull (z : Station W φ m B γ N n) (h : z.gauge.Room w) : Set State :=
  convexHull ℝ {e : State | ‖direction e‖ ≤ Real.exp (10*(n:ℝ)) ∧ z.transported h (direction e)}

theorem Station.mem_hull (z : Station W φ m B γ N n) (h : z.gauge.Room w)
    (hu : ‖direction a₀‖ ≤ Real.exp (10*(n:ℝ))) (hm : z.transported h (direction a₀)) :
    a₀ ∈ z.hull h :=
  subset_convexHull ℝ _ ⟨hu,hm⟩

theorem visit_hull_rate (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hv : 0 ≤ V) (hb : 4*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (hk : 0 < κ)
    (hk' : 400000*κ ≤ γ) :
    ∀ᶠ N in atTop, ∀ {M L a b : ℝ} {n : ℕ} {w : Input},
      Visit W φ m B J V N M L n a b w → w.1 ∈ Ioo a b →
      ∀ (z : Station W φ m B γ N n) (hw : ∀ᶠ u in 𝓝 w, z.gauge.Room u)
        {a₀ : State}, a₀ ∈ z.hull hw.self_of_nhds →
        Meter.LowRate ν₀ N z.modes w (direction a₀) (modePrice κ N) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Gauge.account W φ m.half B)
  have hγ : 0 < γ := by linarith only [hb,s.beta]
  have hκ : 606*κ ≤ 1 := by linarith only [hk',hu]
  filter_upwards [eventually_ge_atTop (12:ℝ),eventually_ge_atTop (3*U),
    visit_safe m hg hc hclip hv hb, visit_harmonic_budget (half_pos s.beta) hu hk',
    strip_time hγ (half_pos (half_pos s.beta)),
    eventually_ge_atTop (3*Shot.transportStart (d.s.β/2/2)),signed_budget hk hκ]
    with N hn hn' hr he ht hu' hh M L a b n w h hi z hw a₀ hm
  have h₀ : 0 < N := by linarith only [hn]
  have h₁ := (h.scale_range (by linarith only [hn])).1
  have h₂ : -(n:ℝ) ≤ -γ*N := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hu h₀.le,h₀]
  have ha := hU _ (show U ≤ (n:ℝ) by linarith only [hn',h₁]) z.gauge
  have hs := hr h hi z hw.self_of_nhds
  have ht' := ht
  rw [Shot.visit_time] at ht'
  have hv : z.hull hw.self_of_nhds ⊆ {e : State | ‖direction e‖ ≤ Real.exp (10*(n:ℝ)) ∧
      z.shot.HarmonicSigned hw.self_of_nhds (direction e) (signedPrice κ N)} := by
    refine convexHull_min ?_ (z.shot.harmonic_convex hw.self_of_nhds ha h₂ ht' hw _)
    rintro e ⟨hnorm,U',D,htr,hp,hd,hd'⟩
    exact ⟨hnorm,z.shot.harmonic_signed_of_transport hw.self_of_nhds ha h₂ ht' hw
      hnorm hs (by linarith only [h₁,hu']) htr hp hd (he h₁ hd')⟩
  obtain ⟨hp,hd⟩ := hv hm
  exact (z.shot.harmonic_pass hw.self_of_nhds ha h₂ ht hw hp hs hd
    (by linarith only [hn] : 1 ≤ N) (hh h₁)).rate hw h₀ (Real.exp_pos _)

/-- It suffices to check a restriction on the velocities of the measuring
rule. No estimates on velocities excluded by the rule are needed. -/
theorem visit_rates_of_hull (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hv : 0 ≤ V) (hb : 4*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (hk : 0 < κ)
    (hk' : 400000*κ ≤ γ)
    (hr : ∀ᶠ N in atTop, ∀ {M L a b : ℝ} {n : ℕ} {w : Input},
      Visit W φ m B J V N M L n a b w → w.1 ∈ Ioo a b →
      ∀ (z : Station W φ m B γ N n) (hw : ∀ᶠ u in 𝓝 w, z.gauge.Room u)
        (v : StripField State), v.Smooth → (r.tests M n).Works (r.domain M n) v →
        v.joint w ∈ z.hull hw.self_of_nhds) :
    ∀ᶠ N in atTop, VisitRates W φ m B J V γ N r κ := by
  filter_upwards [visit_hull_rate m hg hc hclip hv hb hu hk hk',hr]
    with N hp hr h x M L a b hx hi v hs hw
  exact hp hx hi (h.atPoint x) (h.around x) (hr hx hi _ (h.around x) v hs hw)

end Batch
end Critical.Shield.Method.Vary
