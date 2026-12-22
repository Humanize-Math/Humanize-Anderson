import Critical.TransitArcVisitRates
import Critical.TransitArcVisitOutput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitAllowedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



/-- The extra constraint is used only at an interior visit, at the same
scale and reference matrix as the strip comparison. -/
def HarmonicAllowed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V γ M κ : ℝ) (n : ℕ) (w : Input) : Set State :=
  {e | ∀ {N L a b : ℝ}, Visit W φ m B J V N M L n a b w → w.1 ∈ Ioo a b →
    ∀ (z : Station W φ m B γ N n) (hw : ∀ᶠ u in 𝓝 w, z.gauge.Room u),
      z.gauge.Account (Real.exp (2*(n:ℝ))) → -(n:ℝ) ≤ -γ*N →
      radiusTime (-γ*N) ≤ d.s.β/2/2 →
      ‖direction e‖ ≤ Real.exp (10*(n:ℝ)) ∧
        z.shot.HarmonicSigned hw.self_of_nhds (direction e) (signedPrice κ N)}

theorem harmonicAllowed_convex (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V γ M κ : ℝ) (n : ℕ) (w : Input) :
    Convex ℝ (HarmonicAllowed W φ m B J V γ M κ n w) := by
  intro u hu v hv a b ha hb he N L a₁ a₂ h hi z hw hc ht hy
  exact z.shot.harmonic_convex hw.self_of_nhds hc ht hy hw (signedPrice κ N)
    (hu h hi z hw hc ht hy) (hv h hi z hw hc ht hy) ha hb he

theorem harmonicAllowed_outside (h : ¬∃ L, Site W φ m B J V M L n w)
    (hv : 0 ≤ V) (hb : 2*d.s.β ≤ 1) (g : Gauge W φ m B (-w.1))
    (g' : Gauge W φ m.half B (-w.1)) (e : State) :
    e ∈ HarmonicAllowed W φ m B J V γ M κ n w := by
  intro N L a b ht hi
  exact (h ⟨L,ht.site hi hv hb g g'⟩).elim

theorem visit_rates_of_allowed (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hv : 0 ≤ V) (hb : 4*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (hk : 0 < κ)
    (hk' : 400000*κ ≤ γ)
    (hr : ∀ᶠ M in atTop, ∀ {n : ℕ} {w : Input}, w ∈ Trajectory.stateBox n →
      ∀ v : StripField State, v.Smooth → (r.tests M n).Works (r.domain M n) v →
      v.joint w ∈ HarmonicAllowed W φ m B J V γ M κ n w) :
    ∀ᶠ N in atTop, VisitRates W φ m B J V γ N r κ := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Gauge.account W φ m.half B)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hr
  have hγ : 0 < γ := by linarith only [hb,s.beta]
  have hκ : 606*κ ≤ 1 := by linarith only [hk',hu]
  filter_upwards [eventually_ge_atTop (12:ℝ),eventually_ge_atTop (3*U),
    visit_safe m hg hc hclip hv hb,strip_time hγ (half_pos (half_pos s.beta)),
    signed_budget hk hκ,eventually_ge_atTop (2*T)]
    with N hn hn' hr ht hh ht' H x M L a b h hi v hs hv
  have h₀ : 0 < N := by linarith only [hn]
  have h₁ := (h.scale_range (by linarith only [hn])).1
  have h₂ : -(x.n:ℝ) ≤ -γ*N := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hu h₀.le,h₀]
  let z := H.atPoint x
  have hw := H.around x
  have ha := hU _ (show U ≤ (x.n:ℝ) by linarith only [hn',h₁]) z.gauge
  have ht₀ := ht
  rw [Shot.visit_time] at ht₀
  obtain ⟨hp',hd⟩ := hT M (by linarith only [ht',h.low]) h.state_box v hs hv h hi z hw ha h₂ ht₀
  exact (z.shot.harmonic_pass hw.self_of_nhds ha h₂ ht hw hp' (hr h hi z hw.self_of_nhds) hd
    (by linarith only [hn] : 1 ≤ N) (hh h₁)).rate hw h₀ (Real.exp_pos _)

end Batch
end Critical.Shield.Method.Vary
