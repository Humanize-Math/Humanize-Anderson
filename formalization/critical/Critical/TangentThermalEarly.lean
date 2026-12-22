import Critical.TangentThermalRoot
import Critical.TangentThermalInitialTerms

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalEarlyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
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


open Tangent.Origin Outer.Modulation Outer.Start
open TwoLoop.Physical

/-- Price of the whole first strip from the initial Gaussian field.
At shared mesh times this includes the two distinct insertion states. -/
theorem first_strip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J C : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    θ ≤ 1/5000000000 → d.Pulses → w ∈ Plate β J A →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ},
      |a| ≤ 2*C*Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1 ^ 2 →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) (hj : 0 < Tangent.Radii.count N A θ),
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        d.Opening X hj (d.request p z.size x X 0) := by
  obtain ⟨d₀⟩ := RollingNoise.Six.jet_split φ
  obtain ⟨C₀,R,h₀',hR,hf⟩ := Optic.flight_ready W φ m B J d₀
  obtain ⟨D,hD,hr⟩ := Optic.raw_price q.beta
  have hB := (Shot.block_price (zero_le_one.trans (h₀'.trans hR))).1
  filter_upwards [hf,Optic.expansion,reach_cost (K:=D*(7*Shot.blockPrice R)),
    grows.eventually (eventually_ge_atTop (1024*C)),eventually_ge_atTop (800:ℝ)] with N hu hk hl ht hn
  intro A θ M w s d he hp hy h hg hq a b ha hb x hj z p X l hi t hx hm h₁ u
  let r : s.Optic t l := ⟨h₁,hx⟩
  have hN := zero_lt_one.trans d.fit.positive
  have hi' := d.early_steps h hi.2 hj hm (hk he)
  have hc : (d.room.self_of_nhds).Activation l (Real.exp (-β*A)) := by
    intro k hkl i
    exact (hp hj k (hkl.trans_le hi.2) i).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [d.small]) s.pos.le))
  obtain ⟨hF,hS⟩ := hu (d.room.self_of_nhds) r hi'.2 hi'.1 hy hc
  have hv : (d.room.self_of_nhds).data.g = w.2.1.2.1 := (values (d.room.self_of_nhds).pos w.2.1 (d.room.self_of_nhds).inside).2.1
  have hy' := d.initial_size h hg hq x X
  have heq : X = Tangent.Match.trial a b (d.room.self_of_nhds).data.g x := by rw [hv];rfl
  change Readings.size (w.2.1.2.1/(root N)^2) x ≤ d.request p z.size x X 0 at hy'
  rw [←hv] at ha hb hy'
  obtain ⟨ha',hb'⟩ := Shot.matched_rates hS ht ha hb
  have hs : 1 ≤ N^θ := Real.one_le_rpow d.fit.positive.le d.fit.power.le
  have h₂ : Real.exp t/2 ≤ (N^θ)^2*(Tangent.Radii.radius N A θ 0) :=
    (half_le_self (Real.exp_pos _).le).trans hi'.2.right
  have hu' := hF.composite d.room (by positivity) (d.fit.pos (Nat.zero_le _)) h₂
    (one_le_pow₀ hs) ha' hb' hy' heq
  have h₃ := hr r (d.room.self_of_nhds) (d.narrow hn hj hm.2) d.room hu' u
  have hie := d.first_raw r X u
  rw [hie]
  refine (release_early h₃ ((d.room.self_of_nhds).safe_meas h₁) (by decide : 8 ≤ 128)).mono ?_
  have hH : 0 ≤ d.request p z.size x X 0 :=
    d.request_pos p (by
      change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
      have := zero_lt_one.trans d.fit.positive
      positivity) x X (Nat.zero_le _)
  have h₄ : D*(7*Shot.blockPrice R)*((N^θ)^2)^2 ≤ Cubic.Warm.reach N/4 := by
    have hh := hl he
    rw [mul_assoc (D*(7*Shot.blockPrice R)),← pow_mul,← pow_add] at hh
    rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 2*2 ≤ 8*5+2))
      (by positivity : 0 ≤ D*(7*Shot.blockPrice R))).trans (hh.trans ?_)
    have hpos : 0 ≤ Cubic.Warm.reach N := by unfold Cubic.Warm.reach; positivity
    linarith only [hpos]
  rw [show D*(7*Shot.blockPrice R*((N^θ)^2)^2*d.request p z.size x X 0) =
    D*(7*Shot.blockPrice R)*((N^θ)^2)^2*d.request p z.size x X 0 by ring]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hH)
    (pow_nonneg (Alarm.Mass.pos t).le 3)).trans_eq (by ring)
end Board
end Gauge
end Critical.Shield.Method.Vary

