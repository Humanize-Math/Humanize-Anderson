import Critical.MeterTrialLines
import Critical.MeterTrialSlots
import PaperAlignment.FractionViews

/-! Fixed-fraction version of MeterTrialLines and MeterTrialSlots.
The full-trajectory center condition is replaced by safety through exp(-A/100). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_meterTrialLinesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus

def FractionTrialLines (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ)
    (n r : ℕ) (c F : ℝ) : Prop :=
  ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    ∀ {i : ℕ}, s.FractionSafe w → ⌊A⌋₊ = i → A = max N (i:ℝ) →
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
    ∀ {a b : ℝ}, |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1)^2 →
      d.SlotTrials n r h hg hq a b c F

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_meterTrialSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus

open Even Shot.Backheat

/-- Only the transport and Green errors for nonzero directions remain.
The frozen survey supplies the jump term uniformly over all directions. -/

theorem fraction_trial_slots {q₀ q₁ n r k : ℕ} {c F : ℝ}
    (hquiet : QuietOffer W φ m B J R N θ M c F)
    (h8 : EighthPrices W φ m B J C N θ M n r)
    (hraw : TrialSize W φ m B N) (hpair : InnerPrices W φ m B N)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/5000000000) (hθr : 2 ≤ θ*r)
    (hsec : 0 < c) (hsec' : c*(163850*focusRatio m) ≤ 1/3200)
    (hf : 0 ≤ F) (hnear : nearThreshold m φ M ≤ F)
    (hv : d.ViewPrices C q₀ q₁) (hv' : d.ViewPrices C n r)
    (ht : FractionTrialViews W φ m B J R N θ M (2*q₀*q₁+1))
    (ht' : FractionTrialViews W φ m B J R N θ M (2*n*r+1))
    (hc : s.FractionSafe w) (hl : ⌊A⌋₊ = k) (he : A = max N (k:ℝ))
    (hp : w ∈ Plate β J A) (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hs : d.SafeCost) (hcert : d.Certified) (hpulses : d.Pulses) (hsound : d.Sound n r)
    (hprices : d.ArcPrices (2*historyExponent m+60))
    (g : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    {a b : ℝ} (ha : |a| ≤ N) (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hA : |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1)^2)
    (hroute : d.LiveTrialRoutes g hg hq a b) :
    d.SlotTrials q₀ q₁ g hg hq a b c F := by
  let z := g.geometry d.fit hg hq
  let p := z.budget g.ready
  have hh₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hp.1
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans g.ready.large) _)
  have hpt (x : TangentV) (j : ℕ) (hj : j < p.J) :
      let X := Tangent.Match.trial a b p.g x
      d.PointRoute X j p.g (d.request p z.size x X j) := by
    intro X
    let H := d.request p z.size x X j
    have hh : 0 ≤ H := d.request_pos p hz x X hj.le
    have hp' (y : PT) :
        eLpNorm (d.moved hj X y) 128 (d.pointLaw (j+1)) ≤
          ENNReal.ofReal (d.propagationCost X j p.g + reserve N H) ∧
        eLpNorm (d.transferError hj X y) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal (reserve N H) := by
      by_cases h : forward (r₀) p.g X = 0
      · obtain ⟨h₁,h₂⟩ := d.trial_idle hj h y
        rw [h₁,h₂]
        exact ⟨bot_le,bot_le⟩
      have hh' : 0 < H := by
        have h₁ : 0 < Real.exp (13*A)*H :=
          (norm_pos_iff.mpr h).trans_le (d.trial_request g hg hq ha hb x hj.le)
        exact pos_of_mul_pos_right h₁ (Real.exp_pos _).le
      exact hroute x j hj h hh' y
    refine ⟨fun _ y => (hp' y).1,fun _ y => (hp' y).2,?_⟩
    intro _ y
    exact ((ht d hc hl he hp hy g hg hq ha hb x).2 j hj y).trans
      (ENNReal.ofReal_le_ofReal (jumpLimit_le g.ready.large hh))
  obtain ⟨F₀,hsize⟩ := hraw d hs hp g hg hq ha hb
  have hold : d.SlotTrials n r g hg hq a b 0 F₀ := by
    refine hv' d.sensor_signals hs hh₀ g hg hq ha hb 0 F₀ ?_
    intro x X
    exact ⟨(ht' d hc hl he hp hy g hg hq ha hb x).1,fun j hj => ⟨hsize x hj,hpt x j hj⟩⟩
  refine hv d.sensor_signals hs hh₀ g hg hq ha hb c F ?_
  intro x X
  refine ⟨(ht d hc hl he hp hy g hg hq ha hb x).1,?_⟩
  intro j hj H
  have hi := hquiet d hp hy hs hcert g hg hq ha hb x hj
  refine ⟨hpair d d.sensor_signals hs hp hθ g hg hq ha hb x hj c F hnear ?_,hpt x j hj⟩
  exact h8 d hθ' hcert hs hprices hθr hsound hpulses hp g hg hq ha hA hb
    x hj 0 F₀ (hold x j hj).1 c F _ hsec hsec' hf hi

end Board
end Gauge
end Critical.Shield.Method.Vary
end
