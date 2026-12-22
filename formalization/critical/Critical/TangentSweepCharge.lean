import Critical.TangentSweepSelection
import Critical.TangentDuoFree
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 250000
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



open Shot Alarm.Mass
variable {k r n : ℕ}

def SweepCharges (c : ℝ) : Prop :=
  ∀ {X : TangentV} {H C : ℝ}, d.Scalable X H c → 0 ≤ H → ∀ {k} (hk : k ≤ endIndex),
  ∀ {r o i : ℕ}, ∀ (hi : i ≤ endIndex), Regime C N θ → 2 ≤ θ*r → i+2*r ≤ k → k ≤ i+o →
    d.charge hi X ≤ A^(o+1)*H →
    ∀ (p : Ends) {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
    μ ≤ (ν₀).restrict ((h₀).safe (indices k)) →
    (∀ᵐ z ∂μ, d.absent hi (indices k) (rtime k) p z) →
    Capped μ 128 (d.sweepMark hi X (d.site hk) (sweepLog A (rtime k))
      (sweepBase A (d.site hk)) p)
      (A^(oldPower o)*H/(d.site hk).S^3)

theorem sweep_charges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), d.SweepCharges c := by
  obtain ⟨B₀,D,γ,_,_,hγ,h⟩ := earlier_sweep q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and ((cross_small hγ c D).and (thin_large.and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),eventually_ge_atTop B₀]
    with N hn hn' hn''
  intro A θ M s w d X H C hs hH k hk r o i hi hR hr hik hki hD p μ _ hμ hv
  obtain ⟨h₂,h₃,h₄,hβ⟩ := h₀' A (hn.trans d.fit.low)
  let t := Real.log (Tangent.Radii.radius N A θ k)
  have he : i ≤ k := by omega
  have hh := d.radius_upper hk
  have ha : 2 ≤ A := by linarith only [hn'.trans d.fit.low]
  have hw : radiusTime t = (d.site hk).S := by
    unfold t
    rw [d.site_time,radiusTime,Real.exp_log (d.fit.pos hk)]
  have hx := s.scheduled d.fit d.small hi
  have ht' : (d.site hi).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(Real.log (radius N A θ i))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact ((h₂ s).2.2 d.room.self_of_nhds hx.bound hx.arc).start
  have hs₁ := d.sweep_lag hk (by linarith only [hn']) hr hik
  have hs₂ : radiusTime t ≤ A^(4*(o+2))*(d.site hi).S := by
    rw [hw,d.site_time,d.site_time]
    exact (d.fit.site_ratio hR he hk).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
        (Nat.mul_le_mul_left 4 (show k-i ≤ o+2 by omega))) (sq_nonneg _))
  have hk' := s.scheduled d.fit d.small hk
  have ht := d.narrow (t:=t) hn' hk le_rfl
  have hu : radiusTime t ≤ 1 := pow_le_one₀ (Real.exp_pos _).le ht.1
  have hf : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith : 1 ≤ A)
  obtain ⟨hc₀,hU,hL,hb⟩ := sweep_lower (A:=A) (t:=t) hf hu (d.site hk) hw
  have hl := d.level_le hk he hR
  have he' := h d (l:=level s N θ k) hi X hs (h₂ s) hβ ha hl hk'.bound (t:=t) hk'.arc
    ht (h₄ hh) (u:=sweepLog A t) (c₀:=sweepBase A (d.site hk)) hc₀ hU hs₁ hL hb p
    (hμ.trans (Measure.restrict_mono (Shot.later_safe d.room.self_of_nhds hl) le_rfl)) hv
  rw [←hw]
  exact he'.mono (reduced_price (hn''.trans d.fit.low) ha (d.site hi).positive
    (Alarm.Mass.pos _) hu hH (d.charge_nn _ X) hD (h₃ (d.site hi).positive ht') hs₂)

end Board
end Gauge
end Critical.Shield.Method.Vary
