import PaperAlignment.CommonSafeSite
import PaperAlignment.TargetSpan
import PaperAlignment.CommonSegmentBundle
import PaperAlignment.CommonSegmentOrbitRanges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeRotationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M}

theorem SafeOrbitSite.rotate {h : g.Room (-M,b r,0)}
    (e : g.SafeOrbitSite b r l y N σ J R C L)
    (w : RotationRange W φ m B J R N M δ C f₀ C₁ K₀ A₀ H P₀ V₀)
    (d₀ : h.RotatingArc (arcDirection b r l (σ • L)) L y N σ f₀ C₁ K₀ A₀)
    (p₀ : g.Shot y) (hr : r ∈ Ioo (0:ℝ) 1) {u₀ : Fast}
    (h₁ : |u₀.1| ≤ N*σ) (h₂ : u₀.2 = (N*σ) • L)
    (hclock : Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/σ) * (N*σ) =
        u₀.1) :
    h.CubicBalance p₀ (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) := by
  have hb₀ : β ≤ 1 := by linarith only [q.short]
  have q₁ : g.Shot (-β*M) :=
    g.strip_shot (by linarith only [mul_le_mul_of_nonneg_right hb₀ g.pos.le]) le_rfl
  have hband := (first_range (zero_lt_one.trans_le w.large) e.lower e.upper
    (e.regular.domain _ (Ioo_subset_Icc_self hr))).2
  have hterm := e.terminal.mono (mul_le_mul_of_nonneg_right w.price e.positive.le)
  have hy : y ≤ 0 := e.stop.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_pos zero_lt_two q.beta).le) g.pos.le)
  have hJ : 0 ≤ J := by linarith only [w.cost]
  have htrial := d₀.ready (δ:=δ) (w:=u₀) w.log w.beta e.interior e.safe w.lifts e.positive
    w.move w.wide w.earlyQuarter w.bound w.amount hterm q₁ w.back e.free e.unit e.mass e.slope
    w.size w.start w.scalar e.small hband w.second w.first w.margin w.scale e.start e.stop p₀
    w.early w.prices w.turn w.positive w.major w.floor w.mesh w.rate hclock
  exact (htrial.joint (hu:=w.beta) w.back e.interior e.safe e.free p₀ e.stop e.positive e.unit
    e.mass e.slope w.size w.start w.origin w.move w.wide w.early w.switch e.start hy hJ w.rate
    w.height w.ordinary w.earlyQuarter w.bound w.amount hterm w.reflected w.nonneg w.lifts w.fold
    w.angle w.log w.prices w.turn w.positive w.rotation w.limit h₁ h₂).1

#print axioms SafeOrbitSite.rotate
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M}

variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "n₀" => g.grid.firstFace y
local notation "D₁" => g.gridPhase n₀ (b r)
local notation "α₀" => kinetic (b r)

theorem SafeOrbitSite.segment_source
    (e : g.SafeOrbitSite b r l y N σ J R C L)
    (w : RotationRange W φ m B J R N M δ C f₀ C₁ K₀ A₀ H P₀ V₀)
    (s : g.SafeOrbitSupply y N J R C ξ C₁ α₁ f₀ K₀ A₀)
    (p₀ : g.Shot y) (hr : r ∈ Ioo (0:ℝ) 1) {u₀ : Fast}
    (h₁ : |u₀.1| ≤ N*σ) (h₂ : u₀.2 = (N*σ) • L)
    (hclock : Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/σ) * (N*σ) =
        u₀.1)
    (hrep : g.ReplayWindow J d) (ht : τ (-y) ≤ 1)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048)
    (hd : HasDerivAt (fun t => kinetic (b t)) (σ • L) r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase n₀ (b u)) (τ (-y)) a z) (Q z) r)
    (hq : Meter.KernelReader W Q) (hmark : Meter.Mark Q) :
    Nonempty (Room.OrbitBundle g n₀ (b r) (τ (-y)) a Q N ξ σ C₁ α₁) ∧
      Room.PlainBalance (D₁) P (τ (-y)) a (α₀) Q L σ (N^(-(2*δ))) := by
  obtain ⟨⟨d₁⟩,hrot⟩ := s (a:=a) (Q:=Q) e e.free.around.self_of_nhds hr hs ha hd hp hq hmark
  have hh := hs _ (Ioo_subset_Icc_self hr)
  have hg := (p₀.gap_prefix g e.safe.toInside hh hh).origin
  have ha' := (p₀.gap_prefix g e.safe.toInside hh
    (ha.trans (by linarith only [q.beta]) : ‖a‖ ≤ β/1024)).origin
  have hbal := e.rotate w hrot p₀ hr h₁ h₂ hclock
  have hy : -M ≤ y := by linarith only [e.start,g.pos]
  have hy' : y ≤ -β*M := by linarith only [e.stop,mul_pos q.beta g.pos]
  exact ⟨d₁.segment_source hg ha',Room.segment_plain hbal hrep hy hy' ht e.free e.regular hr
    w.large e.lower w.cost hs ha e.positive e.unit hd e.slope e.mass hp hq w.rate⟩

#print axioms SafeOrbitSite.segment_source
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeBundleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M}

variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "n₀" => g.grid.firstFace y
local notation "D₁" => g.gridPhase n₀ (b r)
local notation "α₀" => kinetic (b r)

structure SafeOrbitRange (g : Gauge W φ m B M) (y N J R δ ξ C : ℝ) where
  f₀ : ℝ
  C₁ : ℝ
  K₀ : ℝ
  A₀ : ℝ
  H : ℝ
  P₀ : ℝ
  V₀ : ℝ
  α₁ : ℝ
  β₀ : ℝ
  rotation : RotationRange W φ m B J R N M δ C f₀ C₁ K₀ A₀ H P₀ V₀
  supply : g.SafeOrbitSupply y N J R C ξ C₁ α₁ f₀ K₀ A₀
  replay : ∃ C₀ Z θ : ℝ, ∃ d : GridDrop.Rates β C₀ Z θ, Nonempty (g.ReplayWindow J d)
  span : Room.TargetColumns W φ m B J R ξ N C₁ α₁
  motion : Room.MotionReady W φ m B ξ C₁ α₁ N
  mean : Meter.MeanWindow (β/2) heatCost ξ δ C₁ α₁ N
  reference : Meter.ReferenceWindow (β/2) heatCost β₀ N
  signal : Meter.SignalWindow (β/2) heatCost α₁ ξ δ N
  compare : α₁ ≤ β₀
  large : 1 ≤ C₁

theorem safe_orbit_range_closing (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hξ : 0 < ξ) (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2) :
    ∀ᶠ N : ℝ in atTop, ∀ {M y r l Z J R C D₀ H : ℝ} {g : Gauge W φ m B M}
      {a m₀ L : Coordinates.Kinetic} {b : ℝ → State} {Q : (ℕ → Ω) → UnitTorusOperator}
      {u₀ : Fast},
    g.SafeOrbitSite b r l y N (Z/N) J R C L →
    SafeOrbitRange g y N J R δ ξ C →
    g.Shot y → r ∈ Ioo (0:ℝ) 1 →
    |u₀.1| ≤ N*(Z/N) → u₀.2 = (N*(Z/N)) • L →
    Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/(Z/N)) * (N*(Z/N)) =
        u₀.1 →
    (∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024) →
    ‖a‖ ≤ β/2048 → ‖m₀‖ ≤ β/1024 →
    HasDerivAt (fun t => kinetic (b t)) ((Z/N) • L) r →
    (∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u)) (τ (-y)) a z) (Q z) r) →
    Meter.KernelReader W Q → Meter.Mark Q →
    -M+Real.log 32/2 ≤ y → 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1 →
    ‖kinetic (b r)-a‖ ≤ (M^4)⁻¹ → 0 < Z → 1 ≤ H → 256/β ≤ D₀ →
    ‖a‖+N^(-(2*δ)) ≤ Meter.radius →
    let d := g.gridPhase (g.grid.firstFace y) (b r)
    Meter.SegmentSafe d (τ (-y)) a m₀ (τ (-y)/(β/2)) →
    N*Meter.primary law₀ d (τ (-y)) a ∈ Icc (1:ℝ) (256/β) →
    |N*Meter.velocity law₀ d (τ (-y)) a L Q (Z/N)| ≤ H →
    Meter.SegmentBandBounds law₀ d (τ (-y)) a m₀ Q N (N^ξ) (N^(2*ξ)*(Z/N)) ∧
    Meter.Finish law₀ d (τ (-y)) a L Q Z N D₀ (N^(-(2*δ))) H := by
  filter_upwards [Room.segment_closing W φ m B hξ hd hx] with N hclose
  intro M y r l Z J R C D₀ H g a m₀ L b Q u₀ e o p₀ hr h₁ h₂ hclock hs ha hm hder hp hq hmark
    hstart hπ hnear hz hH hD hwidth d hsafe hpri hvel
  have hy : -M ≤ y := by linarith only [e.start,g.pos]
  have hy' : y < -β*M := by linarith only [e.stop,mul_pos q.beta g.pos]
  have ht : τ (-y) ≤ 1 := by
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (hy'.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) g.pos.le)))
  obtain ⟨_,_,_,_,⟨hw⟩⟩ := o.replay
  obtain ⟨⟨d₁⟩,hbal⟩ := e.segment_source o.rotation o.supply p₀ hr h₁ h₂ hclock hw ht hs ha hder hp hq hmark
  have hh := hs _ (Ioo_subset_Icc_self hr)
  have hg := (p₀.gap_prefix g e.safe.toInside hh hh).origin
  have hD₁ : 1 ≤ D₀ := le_trans ((le_div_iff₀ q.beta).mpr (by linarith only [q.short])) hD
  have hmodel : N*Meter.primary law₀ d (τ (-y)) a ∈ Icc (1/D₀) D₀ :=
    ⟨(div_le_one (zero_lt_one.trans_le hD₁) |>.mpr hD₁).trans hpri.1,hpri.2.trans hD⟩
  exact hclose d₁ p₀ (hh.trans (by linarith only [q.short])) hg hsafe
    (ha.trans (by linarith only [q.short])) (hm.trans (by linarith only [q.short]))
    ht hπ e.lower hz o.mean hq o.reference o.compare o.large o.motion hy hy'
    (fun hx => o.span g e.lower e.upper e.safe hh e.interior p₀ hstart hy' hx d₁.ht)
    hnear hmark o.signal hbal e.unit (e.unit.trans hH) hwidth hmodel hpri.2 hvel

#print axioms safe_orbit_range_closing
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeOrbitRangesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M}


theorem safe_orbit_ranges
    (hw : Batch.SafeAdaptiveWindows W φ m B R ξ) (family : Family m)
    (hb : β ≤ 1/100000000) (hB : 0 < B) (hR : 0 ≤ R) (hd : δ < 1/200) (hd₀ : 0 ≤ δ)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∀ᶠ J in atTop, ∀ C ≥ (0:ℝ), ∃ H : ℝ, ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M → M ≤ 2*N →
      ∀ g : Gauge W φ m B M, ∃ o : SafeOrbitRange g (-N/100) N J R δ ξ C, o.H = H := by
  have hp := q.beta
  have hheat : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨a₀,ha₀,hready⟩ := Room.motion_ready W φ m family.profiles B hξ
    (by linarith only [hξ'])
  obtain ⟨a₁,ha₁,hmean⟩ := Meter.mean_windows (half_pos hp) hheat hξ hξ' hd
  obtain ⟨a₂,ha₂,hsig⟩ := Meter.signal_windows (half_pos hp) hheat hξ hξ' hd
  obtain ⟨β₀,hβ₀,href⟩ := Meter.reference_windows (half_pos hp) hheat
  filter_upwards [hw,rotation_ranges W φ m family hb hB hR hd hd₀,
    Room.target_columns W φ m family hB FixedMass.talenti_sharp_sobolev_four R hξ]
    with J h₀ hrot hsp C hC
  obtain ⟨C₀,Z₀,θ₁,rates,hreplay⟩ := replay_windows W φ m B J
  obtain ⟨M₀,hrp⟩ := eventually_atTop.mp hreplay
  obtain ⟨α₀,hα₀,hcols⟩ := hsp
  obtain ⟨C₁,α₁,f,K₀,hf₁,hf₂,hC₁,hα₁,hk,hK₀,h₁⟩ :=
    h₀ C hC (min β₀ (min α₀ (min a₀ (min a₁ a₂))))
      (lt_min hβ₀ (lt_min hα₀ (lt_min ha₀ (lt_min ha₁ ha₂))))
  obtain ⟨H,P₀,V₀,hrotate⟩ := hrot (C:=C) (A₀:=106) hf₁ hf₂ hC₁ hK₀ (by norm_num)
  refine ⟨H,?_⟩
  have hmin := hk.trans (min_le_right _ _)
  have hmin' := hmin.trans (min_le_right _ _)
  have hmin'' := hmin'.trans (min_le_right _ _)
  have had := Meter.MeanWindow.adaptive (β:=β/2) (B:=heatCost) (δ:=δ)
    (show 0 ≤ C₁ by linarith only [hC₁]) hα₁ hξ (show 0 < ξ/100000 by positivity)
    (by linarith only [hξ])
  have hsad := Meter.SignalWindow.segment_adaptive (β:=β/2) (B:=heatCost) (δ:=δ)
    hα₁ hξ (show 0 < ξ/100000 by positivity) (by linarith only [hξ])
  filter_upwards [h₁,hrotate,eventually_ge_atTop M₀,eventually_ge_atTop (1:ℝ),
    hcols α₁ hα₁ (hmin.trans (min_le_left _ _)) C₁ hC₁,
    hready α₁ hα₁ (hmin'.trans (min_le_left _ _)) C₁ hC₁,
    hmean α₁ hα₁ (hmin''.trans (min_le_left _ _)) C₁ hC₁,
    hsig α₁ hα₁ (hmin''.trans (min_le_right _ _)),href,had,hsad]
    with N hs hr hM hN hcols₀ hready₀ hmean₀ hsig₀ hr₀ hm₀ hs₀ M hl hu g
  have hn := zero_lt_one.trans_le hN
  have hy : -M/100 ≤ -N/100 := by linarith only [hl]
  have hy' : -N/100 ≤ -(2*β)*M := by
    linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,hu,hn]
  have hl₀ : α₁/N^(ξ/100000) ≤ α₁ :=
    div_le_self hα₁.le (Real.one_le_rpow hN (by positivity))
  exact ⟨⟨f,C₁,K₀,106,H,P₀,V₀,_,β₀,hr hl,hs hl hu g hy hy',
    ⟨C₀,Z₀,θ₁,rates,hrp M (hM.trans hl) g⟩,
    Room.TargetColumns.decrease hcols₀ hN hl₀,
    Room.MotionReady.decrease hready₀ (by positivity) hl₀,hm₀ hmean₀,hr₀,hs₀ hsig₀,
    hl₀.trans (hk.trans (min_le_left _ _)),by linarith only [hC₁]⟩,rfl⟩

#print axioms safe_orbit_ranges
end Gauge
end Critical.Shield.Method.Vary
end
