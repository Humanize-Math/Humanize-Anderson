import Critical.MeterSensorPairing
import Critical.TangentThermalSupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sharedCoarseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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

open Cubic.Warm Even




/-- For the auxiliary eighth moment estimate the history lemmas need
no decay in the replacement radius. This lemma supplies the joint
interface at decay exponent zero, using only the global 128th moment.
The nonzero exponent will be proved separately on the quiet event. -/
def TrialSize (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop :=
  ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    d.SafeCost → ∀ {J}, w ∈ Plate β J A →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∃ F : ℝ, ∀ (x : TangentV) {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A θ,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        d.LocalTests X hj p.g H 0 F

theorem radiusIndependent_size (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh₀ : 100 ≤ m.H) :
    ∀ᶠ N in atTop, TrialSize W φ m B N := by
  obtain ⟨γ,_,hx⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (hx.and ((switch_ready W φ m B).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)))))
  filter_upwards [unit_128 W φ m B hp hh₀, travelled W φ m B,eventually_ge_atTop A₀,
    eventually_ge_atTop (200*Real.pi),eventually_gt_atTop (1:ℝ)] with N hu hw ho hN h₁
  intro A θ M C w s d hsafe J hplate ht hg hq a b hy hv
  obtain ⟨hopen,hs,hz⟩ := h₀' A (ho.trans d.fit.low)
  have hi : 0 < insertionRate N*w.2.1.2.1^2/4 := by
    have hn := zero_lt_one.trans h₁
    unfold insertionRate
    positivity
  let D := 24*Real.exp A^28*(3*Real.exp ((2*historyExponent m+60)*A))
  obtain ⟨F,hF⟩ := pow_unbounded_of_one_lt (D/(insertionRate N*w.2.1.2.1^2/4)) h₁
  refine ⟨F,?_⟩
  intro x j hj z p X H
  have hsc := hu d hsafe (by linarith only [s.pos,hplate.1]) ht hg hq hy hv x hj.le
  have hH : 0 ≤ H := by
    refine d.request_pos p ?_ x X hj.le
    have hn := zero_lt_one.trans_le ht.ready.large
    change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
    positivity
  intro l hl t hx' ht' hbound a
  have hb : t ≤ -A/100 := ht'.2.trans (by linarith only [d.radius_upper hj])
  have hport := hopen d.room.self_of_nhds hbound hx' (hs s) (by
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [s.pos,hb]),?_⟩
    rw [← le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [Real.add_one_le_exp (-t),hb,hN,d.fit.low])
  have hu₀ := hsc.slot_estimate (lagged hj) hbound hx' (hs s) hz hport a
  have htv : d.Travelled := hw d (by linarith only [s.pos,hplate.1])
  have hmeas := htv.tested_measurable X
    (lagged hj) hbound hx' a
  have hu₁ : radiusTime t ≤ 1 := by
    have hq₀ := d.room.self_of_nhds.observation_time hbound hx'
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hq₀
    rw [RealAxis.HeatSymbol.time,neg_neg] at hq₀
    exact hq₀
  have hpos := Alarm.Mass.pos t
  have hc (R : ℝ) :
      Capped ν₀ 4 (d.testedMark X (lagged hj) hbound hx' a)
        (insertionRate N*w.2.1.2.1^2*H/(radiusTime t)^3/4*
          Cubic.Warm.loss N 0 F (radiusTime t) R) := by
    refine (((hu₀.bound hmeas).limit (by decide : 4 ≤ 128)).capped).mono ?_
    have hi' : 0 ≤ insertionRate N := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans h₁.le) _)
    have hloo : 0 ≤ D*H := by unfold D;positivity
    calc
      _ = D*H := by unfold D;ring
      _ ≤ D*H/(radiusTime t)^3 :=
        (le_div_iff₀ (pow_pos hpos 3)).mpr (mul_le_of_le_one_right hloo (pow_le_one₀ hpos.le hu₁))
      _ ≤ ((N^F)*(insertionRate N*w.2.1.2.1^2/4))*H/(radiusTime t)^3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hi).mp hF).le hH) (pow_nonneg hpos.le _)
      _ = insertionRate N*w.2.1.2.1^2*H/(radiusTime t)^3/4*(N^F) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [Cubic.Warm.loss,Real.rpow_natCast,zero_mul,neg_zero,Real.exp_zero,mul_one]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
  constructor
  · exact fun R _ _ => hc R
  · intro R _
    refine ⟨0,measurable_const,fun _ => MemLp.zero,?_⟩
    rw [sub_zero]
    exact hc R

end Board
end Gauge
end Critical.Shield.Method.Vary
