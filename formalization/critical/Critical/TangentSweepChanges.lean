import Critical.TangentSweepCollect
import Critical.TangentSweepShare
import Critical.TangentSweepResponse
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepChangesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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

local instance sweepChangesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepChangesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


variable {c' price : ℝ}

set_option maxHeartbeats 650000

theorem sweep_changes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c c' : ℝ) (o : ℕ)
    {price : ℝ} (hprice : 0 ≤ price) :
    ∀ᶠ N in atTop, ∀ {A C θ M J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SafeCost → d.Certified → w ∈ Plate β J A → d.Retention →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ) (x X : TangentV),
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let H := d.request d₀ e.size x X k
      let π := coord (s.grid.firstFace (-Critical.Budget.a*A)+1)
      d.Scalable X H c → d.ActiveViews d₀ e.size x X o →
      |M| ≤ A → (k:ℝ) ≤ A → Price A (4*(o+2)+3) 16 →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      (∀ z, ‖d.room.self_of_nhds.jointRate π (level s N θ k) z‖ ≤ Real.exp (c'*A)) →
      d.PulsePrices price (offsetGain 1/8) →
      d.FrozenHigh X 256 (scaling w A (Tangent.Radii.radius N A θ 0) X) price →
      d.SweepChanges hk X o H := by
  obtain ⟨L,γ,hL,hγ,hy⟩ := Room.sweep_warm q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    (pulse_cost q (pausePower o) zero_lt_one hγ c c' L hprice)
  filter_upwards [sweep_shared W φ m B c o, eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency]
    with N hshared hn hn' hφ hm hdep A C θ M J w s d hs hsafe hcert hw hr h hg hq
      k hk x X e d₀ H π hV hv hM hk' hA hX hx hU hE hF i hi ho p a hκ
  have ha := hn'.trans d.fit.low
  have ht := d.narrow (t:=Real.log (Tangent.Radii.radius N A θ k)) hn' hk le_rfl
  have hu : radiusTime (Real.log (Tangent.Radii.radius N A θ k)) ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le ht.1
  have hf : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [ha] : 1 ≤ A)
  have he : radiusTime (Real.log (Tangent.Radii.radius N A θ k)) = a.S := by
    rw [show a.S = Tangent.Radii.radius N A θ k ^2 from d.site_time hk]
    rw [radiusTime,Real.exp_log (d.fit.pos hk)]
  obtain ⟨hc₀,hU',_,hb⟩ := sweep_lower hf hu a he
  have hp := s.scheduled d.fit d.small hk
  have hwarm := hy d.room.self_of_nhds hp.bound hp.arc ht hc₀ hU' hb
  have hd : ∀ b, i ≤ b → b < k → d.physicalReadings.D b X ≤ A^o*H := by
    intro b hb hbk
    rw [d.reading_charge b (hbk.le.trans hk)]
    exact d.price_lag h hg hq x X hk hbk.le (by omega : k ≤ b+o)
  have h₁ := hshared d hs h hg hq hk x X hV hv hi ho p
  have h₂ := d.sweep_specific hs hsafe hcert hw hr h hk hi.le ho (hφ.trans d.fit.low)
    (hm.trans d.fit.low) (hdep.trans d.fit.low) (by linarith only [ha]) hM hk' hA
    p hγ hL hwarm hV hX hx hd hU hE hF hprice (h₀' A (hn.trans d.fit.low)) zero_lt_one
  rw [d.sweep_shift hκ hk X]
  exact (h₁.add h₂ (by decide)).mono (le_of_eq (by ring))

end Board
end Gauge
end Critical.Shield.Method.Vary
