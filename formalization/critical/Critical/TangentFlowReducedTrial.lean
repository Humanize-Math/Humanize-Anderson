import Critical.TangentThermalVariation
import Critical.TangentThirdPass
import Critical.TangentFlowReduced
import Critical.TangentFlowValue

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowReducedTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

/-! Through supplies the unmarked mean. The marked mean follows by
integration from the measured left endpoint. -/
def MixedMoments (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  let D := Cubic.allowanceScale N
  ∃ J : ℕ → ℝ,
    Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1)) ≤ Cubic.allowanceScale N ∧
    (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let V := history X l b
      Cubic.ThermalVariation (Cubic.force ν₀ (Readout.reference (h₀).data) b V)
        (radiusTime b) (radiusTime b) (Cubic.pairCost (2048*(D*g*H))) ∧
      Cubic.Entries ν₀ V (radiusTime b) D g H) ∧
    ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := s.grid.logPoint (l+1)
      Cubic.ThermalVariation (Cubic.paired ν₀ (history X (l+1) x) - Cubic.paired ν₀ (history X l x))
        (radiusTime x) (radiusTime x) (20480*(2048*(J l*(D*g*H)))) ∧
      Cubic.JumpTerms ν₀ (history X l x) (history X (l+1) x) g H x (J l)



variable {d} in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem MixedMoments.localMoments (h : d.MixedMoments X j w.2.1.2.1 H)
    (hj : j < endIndex) (hp : w ∈ Plate β J A) (hn : 10*R ≤ Cubic.allowanceScale N)
    (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R)) :
    d.LocalMoments X j w.2.1.2.1 H := by
  obtain ⟨K,hb,hf,hc⟩ := h
  have hn' := zero_lt_one.trans d.fit.positive
  refine ⟨Cubic.allowanceScale N,K,by unfold Cubic.allowanceScale; positivity,
    le_rfl,hb,?_,hc⟩
  intro l hl b hx hu
  obtain ⟨h₁,h₂⟩ := hf l hl b hx hu
  refine ⟨h₁,h₂,?_⟩
  have he := hl.2.trans (s.scheduled d.fit d.small hj).bound
  have ht : b ≤ -A/100 := by
    refine hu.2.trans ((Real.log_le_iff_le_exp (d.fit.pos hj)).mpr
      ((d.fit.brackets hj).2.trans (Real.exp_le_exp.mpr ?_)))
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) d.fit.width.le)
  have hs : (s.rolling (-w.1) w.2.1).i.variance = w.2.1.2.1^2 := by
    rw [← s.fixed_rolling hp.1]
    exact congrArg (·^2) (values (s.pos.trans_le hp.1) w.2.1 hp.2.2.toInside).2.1
  rw [(h₀).records_height hp.1 he hx]
  have hv := hy l he b hx ht
  rw [hs] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _))

def MixedPasses (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j < p.J, let H := d.request p z.size x X j
      d.MixedMoments X j p.g H ∧ d.PointPass X j p.g H C

variable {d} in
theorem MixedPasses.measured {h : Regime C N θ} {hg : 0 < w.2.1.2.1}
    {hq : w.2.1.2.1^2*N ≤ 64} {a b : ℝ} (p : d.MixedPasses h hg hq a b)
    (hm : MovingProbes m) (hp : w ∈ Plate β J A)
    (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (ht : θ ≤ 1/400000) (hn : 10*R ≤ Cubic.allowanceScale N)
    (hl : Cubic.LargeScale N) : d.MeasuredPasses h hg hq a b := by
  intro x X i hi H
  obtain ⟨hs,hp'⟩ := p x i hi
  let z := h.geometry d.fit hg hq
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) (z.budget h.ready) hz x X (Nat.le_of_lt hi)
  exact ⟨(hs.localMoments hi hp hn hy).measured hi hg.le hh hl h ht hm,hp'⟩


theorem late_mixed (R : ℝ) : ∀ᶠ n in atTop,
    10*R ≤ Cubic.allowanceScale n ∧ Cubic.LargeScale n ∧ Cubic.Afford n :=
  (((show Tendsto Cubic.allowanceScale atTop atTop from
    tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/400000)).eventually
      (eventually_ge_atTop (10*R))).and (Cubic.largeScale.and Cubic.afford))

variable {d} in
theorem MixedPasses.localPasses {h : Regime C N θ} {hg : 0 < w.2.1.2.1}
    {hq : w.2.1.2.1^2*N ≤ 64} {a b : ℝ} (p : d.MixedPasses h hg hq a b)
    (hm : MovingProbes m) (hp : w ∈ Plate β J A)
    (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (ht : θ ≤ 1/400000)
    (hn : 10*R ≤ Cubic.allowanceScale N ∧ Cubic.LargeScale N ∧ Cubic.Afford N) :
    d.LocalPasses h hg hq a b :=
  (p.measured hm hp hy ht hn.1 hn.2.1).localPasses hm hn.2.2

end Board
end Gauge
end Critical.Shield.Method.Vary


