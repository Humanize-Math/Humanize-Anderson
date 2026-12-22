import Critical.TransitTestedFlight
import Critical.TransitPulseResult
import Critical.TransitSparseApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTestedCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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


variable {f n : ℕ} {len : ℕ → ℕ}
local notation "rad" => Tangent.Radii.radius N A θ

/-- Only the velocities furnished by the shooting construction require a
neighbourhood estimate. They already have a small charge at the chosen annulus. -/
def SweepDirections (G : Trajectory.DirectionTest) (n : ℕ) (J R C K₀ K₁ K₂ : ℝ) : Prop :=
  ∀ k (hk : k ≤ endIndex) (X : TangentV), X.1 = 1 →
    let v := reverseVelocity (r₀) w.2.1.2.1 X
    ‖direction v‖ ≤ Real.exp (8*A) → ‖kinetic v‖ ≤ A^2 →
    Real.exp (-A/88) ≤ rad k → rad k ≤ Real.exp (-A/90) →
    d.charge hk X ≤ 4*(1+C)*Real.exp (-6*A/25) →
    d.SweepRuns hk X J R n K₀ K₁ K₂ → G.Near N n w v

theorem cell_tested {G : Trajectory.DirectionTest} {c₀ F₀ K₀ K₁ K₂ : ℝ} (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (h₁ : 1 ≤ C) (ht : CellsReady s C) (had : AllDirect s w f len) (hmv : MovingProbes m) (hθ : θ ≤ 1/400000)
    (hn : 10*R ≤ Cubic.allowanceScale N ∧ Cubic.LargeScale N ∧ Cubic.Afford N)
    {k : ℕ} (hk : k ≤ endIndex)
    (hl : Real.exp (-A/88) ≤ rad k) (hm : rad k ≤ Real.exp (-A/90))
    (hp : w ∈ Plate β J A) (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hu : FlightRates W φ m B J R N C)
    (he : SlopeReady W φ m B J R N C d.small)
    (hb : d.CellLedger h hg hq n J R)
    (hN : 184*(1+C)*64 ≤ N) (hs : d.SweepDirections G n J R C K₀ K₁ K₂)
    (hP : d.PulseLedger h hg hq n J R c₀ F₀ K₀ K₁ K₂) : d.TestedLedger G h hg hq n J R f len := by
  intro a b hf hc hF hG
  let e := d.price d.cumulant d.fourth
  obtain ⟨hv,hy'⟩ := hu d hp hy hg
  have hh := he s d.room hp hy h d.fit hg hq e a b hf hc (hy' a b hc hf.slope)
  obtain ⟨hp',hh'⟩ := hb a b hf hc hF hG
  have hp' := hp'.localPasses hmv hp hy hθ hn
  refine ⟨hp',?_⟩
  have hi := Passes.iteration h hg hq h₁ (fun X => d.valid_mean X 0 (Nat.zero_le _)) hv hp'.passes
  have hd := (leading_le hp.2.2 (by linarith only [d.small])
    (s.pos.trans_le (Plate.limits hp s.pos.le).1)).2.trans h₁
  intro ρ x p F h₀' h₁' h₂' hv₀ hv₁ hv₂
  have hz := (s.vanish d.fit d.small d.room e x).mpr ⟨h₀',h₁',h₂'⟩
  have hD := Shooting.pad_charge h d.fit hg hq hd hf hh hi ρ hk hl hz
  change (d.price d.cumulant d.fourth).D k x ≤ _ at hD
  rw [d.price_at _ _ hk] at hD
  constructor
  · exact d.cell_stubs h hk hD rfl hv₂ hl hm ht had (hh' ρ h₀' h₁' h₂' hv₀ hv₁ hv₂ k hk hl hm hD)

  have hN₀ : 1 ≤ N := h.ready.large
  have hw : w.2.1.2.1^2 ≤ 64 :=
    (le_mul_of_one_le_right (sq_nonneg _) hN₀).trans hq
  have hv : 0 ≤ 184*(1+C) := by linarith only [h₁]
  have hkin : ‖kinetic (reverseVelocity (r₀) w.2.1.2.1 x)‖ ≤ A^2 := by
    refine hv₁.trans ?_
    have hpow : N^(-1/200:ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN₀ (by norm_num)
    refine (mul_le_of_le_one_right (mul_nonneg hv (sq_nonneg _)) hpow).trans ?_
    exact ((mul_le_mul_of_nonneg_left hw hv).trans hN).trans
      (d.fit.low.trans (by nlinarith only [hN₀,d.fit.low]))
  exact hs k hk x rfl hv₂ hkin hl hm hD
    ((hP a b hf hc hF hG).2 ρ h₀' h₁' h₂' hv₀ hv₁ hv₂ k hk hl hm hD)

end Board
end Gauge
end Critical.Shield.Method.Vary
