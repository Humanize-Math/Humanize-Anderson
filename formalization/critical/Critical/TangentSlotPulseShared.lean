import Critical.TangentSlotPulseCoeff
import Critical.TangentSlotPulsePast
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseSharedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotPulseSharedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseSharedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)



omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ] in
theorem capped_change (a : Contact (ℕ → Ω) β) (p : PT) (U V : (ℕ → Ω) → Op)
    (h : Capped μ 128 (fun z => Reading.jump a z (V z-U z) p) H) :
    Capped μ 128 (pulseChange a U V p) (H / a.S^3) := by
  rw [div_eq_inv_mul]
  refine Capped.weighted h (inv_nonneg.mpr (pow_nonneg a.positive.le _)) ?_
  exact .of_forall fun z => by
    rw [pulse_jump,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a.positive.le _),
      inv_mul_cancel_left₀ (pow_ne_zero _ a.positive.ne')]

theorem shared_pulse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ)
    {χ : ℝ} (hχ : 0 < χ) (o : ℕ) :
    ∀ᶠ N in atTop, ∀ {A C θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → ∀ (h : Regime C N θ)
      (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) (x X : TangentV),
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let H := d.request d₀ e.size x X j
      d.Scalable X H c → d.EarlierGuards d₀ e.size x X j o χ →
      ∀ {i} (hi : i < s.grid.k), i < level s N θ j → ∀ {k} (hk : k ≤ j),
      StopBand (s:=s) (N:=N) (θ:=θ) j o i k →
      ∀ (p : PT) (E : Set (ℕ → Ω)),
      let y := d.room.self_of_nhds.contact hi.le (s.grid.arc_right i)
      let hκ := hk.trans hj.le
      Capped ((ν₀).restrict (d.slotSafe (j+1) E)) 128
        (pulseChange y (d.force hκ hκ X) (d.supplied X hκ i) p)
        (strip χ A*H/2/(s.grid.t (i+1))^3) := by
  obtain ⟨D,γ,hd,hγ,hy⟩ := Room.warm_legs q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (pulse_coeff m (4*(o+2)) o hγ hχ D c)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ)]
    with N hn hn' A C θ M w s d hs h hg hq j hj x X e d₀ H hm hv i hi he k hk hr p E y hκ
  have ht : radiusTime (s.grid.logPoint (i+1)) = s.grid.t (i+1) := by
    have hh := s.grid.logPoint_time (i+1)
    rw [min_eq_left hi,RealAxis.HeatSymbol.time,neg_neg] at hh
    exact hh
  have hr' : radiusTime (s.grid.logPoint (i+1)) ≤ A^(4*(o+2))*(d.site hκ).S := by
    rw [ht,d.site_time]
    exact hr.2.2.2.2
  have hj' := he.trans_le (d.level_le hj (Nat.le_succ j) h)
  have he' : d.slotSafe (j+1) E ⊆ d.room.self_of_nhds.safe i := by
    rw [← hs.safe hi.le]
    exact fun _ hz => d.room.self_of_nhds.frozen_later hj'.le hz.1
  have hH : 0 ≤ H := d.request_pos d₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le
  have hw := (s.grid.logPoint_mono hj').trans (s.scheduled d.fit d.small hj).arc.1
  have hg' := d.pulse_interval (E:=E) h hg hq x X hj he hk hr hv
  have hA := s.pos
  have hb := d.pulse_capped hs hκ X h hi.le (s.grid.arc_right i) hr.2.2.1 hr' hd hγ
    (hy d.room.self_of_nhds hi.le (s.grid.arc_right i) (d.narrow hn' hj hw)) he'
    (show 0 ≤ Real.exp (offsetGain χ/8*A)*(A^o*H) by positivity) hg' hm p
  have hu := capped_change y p _ _ (hb.mono (h₀' A (hn.trans d.fit.low) hH))
  have htime : y.S = s.grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-s.grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hi]
  rw [htime] at hu
  exact hu

end Board
end Gauge
end Critical.Shield.Method.Vary
