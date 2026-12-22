import Critical.TangentSweepHistory
import Critical.TangentSweepChange
import Critical.TangentSlotPulseCoeff
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepShareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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

local instance sweepShareSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepShareBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


theorem sweep_shared (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) (o : ℕ) :
    ∀ᶠ N in atTop, ∀ {A C θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → ∀ (h : Regime C N θ)
      (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ) (x X : TangentV),
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let H := d.request d₀ e.size x X k
      d.Scalable X H c → d.ActiveViews d₀ e.size x X o →
      ∀ {i} (hi : i < k), k ≤ i+o → ∀ p : PT,
      let a := d.site hk
      let hκ := hi.le.trans hk
      Capped ((ν₀).restrict (d.room.self_of_nhds.safe (level s N θ k))) 128
        (sweepChange a (sweepLog A (Real.log (Tangent.Radii.radius N A θ k))) (sweepBase A a)
          (d.force hκ hκ X) (d.supplied X hκ (level s N θ k)) p)
        (strip 1 A*H/2/a.S^3) := by
  obtain ⟨D,γ,hd,hγ,hy⟩ := Room.sweep_warm q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (pulse_coeff m (4*o) o hγ zero_lt_one D c)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ)]
    with N hn hn' A C θ M w s d hs h hg hq k hk x X e d₀ H hm hv i hi ho p a hκ
  let t := Real.log (Tangent.Radii.radius N A θ k)
  have ht : radiusTime t = a.S := by
    rw [show a.S = Tangent.Radii.radius N A θ k ^2 from d.site_time hk]
    unfold t radiusTime
    rw [Real.exp_log (d.fit.pos hk)]
  have hr' : radiusTime t ≤ A^(4*o)*(d.site hκ).S := by
    rw [ht,show a.S = Tangent.Radii.radius N A θ k^2 from d.site_time hk,d.site_time]
    exact (d.fit.site_ratio h hi.le hk).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
        (Nat.mul_le_mul_left 4 (show k-i ≤ o by omega))) (sq_nonneg _))
  have hH : 0 ≤ H := d.request_pos d₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hk
  have ht' : Alarm.Thermal.Slender t := d.narrow hn' hk le_rfl
  have hu : radiusTime t ≤ 1 := pow_le_one₀ (Real.exp_pos _).le ht'.1
  have hf : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [hn'.trans d.fit.low] : 1 ≤ A)
  obtain ⟨hc₀,hU,_,hb⟩ := sweep_lower hf hu a ht
  have hA := s.pos
  have hp := s.scheduled d.fit d.small hk
  have hw := hy d.room.self_of_nhds hp.bound hp.arc ht' hc₀ hU hb
  have hg' := d.sweep_history hs h hg hq x X hk hi ho hv
  have hy' := d.sweep_capped hs hκ X h hp.bound hp.arc (d.level_le hk hi.le h) hr' hd hγ
    hw (Set.Subset.refl _)
    (show 0 ≤ Real.exp (offsetGain 1/8*A)*(A^o*H) by positivity) hg' hm p
  exact hy'.mono (div_le_div_of_nonneg_right (h₀' A (hn.trans d.fit.low) hH)
    (pow_nonneg a.positive.le _))

end Board
end Gauge
end Critical.Shield.Method.Vary
