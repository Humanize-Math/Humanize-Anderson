import Critical.TransitArcExclusion
import Critical.TransitArcPhysical
import Critical.TransitArcSigned
import Critical.TransitArcSignedPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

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

theorem Visit.physical_norm (h : Visit W φ m B J V N M L n a b w)
    (hi : w.1 ∈ Ioo a b) (hn : 12 ≤ N)
    (ha : PhysicalColumn W φ m B M c n w a₀) :
    ‖direction a₀‖ ≤ Real.exp (10*(n:ℝ)) := by
  obtain ⟨_,_,_,hp,_⟩ := ha
  obtain ⟨hl,hu,_⟩ := h.open_range hi
  have hh := (h.scale_range (by linarith only [hn])).1
  exact hp.trans (Real.exp_le_exp.mpr (by linarith only [hl,hu,hh,hn]))

theorem visit_rate (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hv : 0 ≤ V) (hb : 4*d.s.β ≤ γ) (hu : γ ≤ 1/4) (hk : 0 < κ) (hk' : 606*κ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {M L a b : ℝ} {n : ℕ} {w : Input},
      Visit W φ m B J V N M L n a b w → w.1 ∈ Ioo a b →
      ∀ (z : Station W φ m B γ N n) (hw : ∀ᶠ u in 𝓝 w, z.gauge.Room u)
        {c : ℝ} {a₀ : State}, PhysicalColumn W φ m B M c n w a₀ →
        z.shot.HarmonicSigned hw.self_of_nhds (direction a₀) (signedPrice κ N) →
        Meter.LowRate ν₀ N z.modes w (direction a₀) (modePrice κ N) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Gauge.account W φ m.half B)
  have hγ : 0 < γ := by linarith only [hb,s.beta]
  filter_upwards [eventually_ge_atTop (12:ℝ),eventually_ge_atTop (3*U),
    visit_safe m hg hc hclip hv hb,signed_budget hk hk',
    strip_time hγ (half_pos (half_pos s.beta))] with N hn hn' hr he ht M L a b n w h hi z hw c a₀ hp hd
  have h₀ : 0 < N := by linarith only [hn]
  have h₁ := (h.scale_range (by linarith only [hn])).1
  have h₂ : -(n:ℝ) ≤ -γ*N := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hu h₀.le,h₀]
  have ha := hU _ (show U ≤ (n:ℝ) by linarith only [hn',h₁]) z.gauge
  have hh := z.shot.harmonic_pass hw.self_of_nhds ha h₂ ht hw
    (h.physical_norm hi hn hp) (hr h hi z hw.self_of_nhds) hd
    (by linarith only [hn] : 1 ≤ N) (he h₁)
  exact hh.rate hw h₀ (Real.exp_pos _)

end Batch
end Critical.Shield.Method.Vary
