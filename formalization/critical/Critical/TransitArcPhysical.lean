import Critical.TransitArcSite

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripPhysicalArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {c : ℝ} {a₀ : State}

/-- Information on the test direction where the physical vector field is chosen. -/
def PhysicalColumn (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B M c : ℝ) (n : ℕ)
    (w : Input) (a₀ : State) : Prop :=
  ∃ (g : Gauge W φ m B (max M (n:ℝ))) (p : g.Shot (-M/100))
    (h : ∀ᶠ u in 𝓝 w, g.Room u),
      ‖direction a₀‖ ≤ Real.exp (8*max M (n:ℝ)) ∧
        p.Physical h.self_of_nhds (direction a₀) (Real.exp (-(2*c*M)))

theorem visit_columns (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m B A))
    (hg' : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hv : 0 ≤ V) (hb : d.s.β ≤ 1/100000000) (J : ℝ) :
    ∀ᶠ N in atTop, ∀ {M L a b : ℝ} {n : ℕ} {w : Input},
      Visit W φ m B J V N M L n a b w → w.1 ∈ Ioo a b →
      ∀ {c : ℝ} {a₀ : State}, a₀ ∈ Gauge.Allowed W φ m B J V M c n w →
        PhysicalColumn W φ m B M c n w a₀ := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    (hg.and (hg'.and (Gauge.rooms W φ m B J V)))
  filter_upwards [eventually_ge_atTop (2*A₀),eventually_gt_atTop (0:ℝ)]
    with N hn hn' M L a b n w h hi c a₀ ha
  have hm : A₀ ≤ M := by linarith only [hn,h.low]
  have hp : 0 < M := by linarith only [hn',h.low]
  have hM : M ≤ max M (n:ℝ) := le_max_left _ _
  obtain ⟨hl,_,hu⟩ := h.open_range hi
  obtain ⟨⟨g⟩,⟨g'⟩,_⟩ := h₀ _ (hm.trans (hM.trans hl.le))
  obtain ⟨v⟩ := (h₀ _ (hm.trans hM)).1
  have hh : 2*d.s.β ≤ 1 := by linarith only [hb]
  have hw := (h₀ _ hm).2.2 v (h.floor hi) hM w hl.le (h.site hi hv hh g g')
  have hx : max M (n:ℝ) ≤ 2*M := hl.le.trans (hu.le.trans h.short)
  have ht := mul_le_mul_of_nonneg_left hx s.beta.le
  have hy : -M/100 ≤ -d.s.β*max M (n:ℝ) := by
    linarith only [ht,mul_le_mul_of_nonneg_right hb hp.le,hp]
  have p := v.strip_shot (by linarith only [hp,hM]) hy
  exact ⟨v,p,hw,h.permitted hi hv hh g g' ha v hw p hw.self_of_nhds⟩

theorem Visit.physical_allowed (h : Visit W φ m B J V N M L n a b w)
    (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (C α₀ : ℝ) (v : StripField State)
    (hw : let r := observe W φ m B J V (Gauge.wideInstrument W φ m B J V hk hd hc C α₀)
          (r.tests M n).Works (r.domain M n) v) :
    v.joint w ∈ Gauge.Allowed W φ m B J V M c n w := by
  have hv := hw w h.state_box
  have ha : v.joint w ∈ Gauge.Allowed W φ m B J V M c n w :=
    sensor_good.mp (wide_good.mp (wide_good.mp (end_good.mp
      (views_good.mp (views_good.mp hv).1).1).1).1).1
  intro L A
  exact @ha L A

end Batch
end Critical.Shield.Method.Vary
