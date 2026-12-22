import Critical.TransitArcRate
import Critical.TransitArcPhysical
import Critical.TransitArcNominal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcMovingTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def VisitSigned (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ N c κ : ℝ) : Prop :=
  ∀ {M L a b : ℝ} {n : ℕ} {w : Input},
    Visit W φ m B J V N M L n a b w → w.1 ∈ Ioo a b →
    ∀ (z : Station W φ m B γ N n) (hw : ∀ᶠ u in 𝓝 w, z.gauge.Room u) {a₀ : State},
      a₀ ∈ Gauge.Allowed W φ m B J V M c n w →
      PhysicalColumn W φ m B M c n w a₀ →
      z.shot.HarmonicSigned hw.self_of_nhds (direction a₀) (signedPrice κ N)

def VisitRates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ N : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∀ (h : StripRange W φ m B J γ N) (x : StripPoint W φ m B J V N), ∀ {M L a b},
    Visit W φ m B J V N M L x.n a b x.w → x.w.1 ∈ Ioo a b →
    ∀ v : StripField State, v.Smooth → (r.tests M x.n).Works (r.domain M x.n) v →
      Meter.LowRate ν₀ N (h.atPoint x).modes x.w (direction (v.joint x.w)) (modePrice κ N)

theorem visit_rates (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m B A))
    (hg' : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hv : 0 ≤ V) (hβ : d.s.β ≤ 1/100000000)
    (hcore : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hb : 4*d.s.β ≤ γ) (hu : γ ≤ 1/4) (hk : 0 < κ) (hk' : 606*κ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {K δ c : ℝ} (hK : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (C : ℝ),
      VisitSigned W φ m B J V γ N c κ →
      VisitRates W φ m B J V γ N
        (observe W φ m B J V (Gauge.wideInstrument W φ m B J V hK hd hc C α)) κ := by
  filter_upwards [visit_columns m hg hg' hv hβ J,visit_rate m hg' hcore hclip hv hb hu hk hk']
    with N hp hr K δ c hK hd hc C hs h x M L a b hx hi v _ hw
  have ha : v.joint x.w ∈ Gauge.Allowed W φ m B J V M c x.n x.w := by
    intro L₁ A₁
    exact hx.physical_allowed hK hd hc C α v hw
  have hf := hp hx hi ha
  exact hr hx hi (h.atPoint x) (h.around x) hf (hs hx hi _ (h.around x) ha hf)

end Batch
end Critical.Shield.Method.Vary
