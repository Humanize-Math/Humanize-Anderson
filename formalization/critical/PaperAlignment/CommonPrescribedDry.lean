import PaperAlignment.CommonPrescribedCost
import Critical.MeterInitial

/-! Initial admissibility, including the independent constant mode. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedDryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Input" => ℝ × State × State
open Method
namespace Position
open RollingNoise.Six
open Gauge (Field Scales retain retain_scaled multiplication bare)
variable {w : Input} (h : Position a w)

def field (z : Space Ω) : Field := Resampling.field φ (Seed.copy W 0) h.data.i z

def raw (z : Space Ω) : Field := w.2.1.2.1 • retain (h.field z)

def Dry (z : Space Ω) := ‖h.raw z‖ < B/h.data.i.ε^2

theorem raw_apply (z : Space Ω) (x : UnitTorus) :
    h.raw z x = ((coupling h.data.i.strength h.data.i.ε * (h.field z x).re : ℝ) : ℂ) := by
  rw [raw,retain_scaled]
  change _ = ((h.data.g * (h.field z x).re : ℝ) : ℂ)
  rw [data,(values h.pos w.2.1 h.inside).2.1]

theorem dry_iff (z : Space Ω) :
    h.Dry z ↔ ∀ x, |coupling h.data.i.strength h.data.i.ε * (h.field z x).re| <
      B/h.data.i.ε^2 := by
  rw [Dry,ContinuousMap.norm_lt_iff _ (div_pos (a.start 0).hb
    (sq_pos_of_pos h.data.i.positive))]
  simp only [h.raw_apply,Complex.norm_real,Real.norm_eq_abs]

theorem dry_value {z : Space Ω} (hz : h.Dry z) :
    h.allowed.base.V z = bare w.2.1.1 (h.raw z) := by
  have he : clampedPotential B h.data.i.strength h.data.i.ε (h.field z) = h.raw z := by
    rw [(clampedPotential_eq_iff (a.start 0).hb.le _).mpr
      (fun x => ((h.dry_iff z).mp hz x).le)]
    exact ContinuousMap.ext fun x => (h.raw_apply z x).symm
  have hc : ContinuousMap.const UnitTorus ((h.data.c-1:ℝ):ℂ) =
      (w.2.1.1-1) • (1:Field) := by
    refine ContinuousMap.ext fun x => ?_
    rw [ContinuousMap.const_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      Complex.real_smul,mul_one,data,(values _ _ h.inside).1]
  change -initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1)
    (Resampling.field φ (Seed.copy W 0) h.data.i z) = _
  rw [initialEffectivePotential,show Resampling.field φ (Seed.copy W 0) h.data.i z =
    h.field z from rfl,he,hc,bare,map_sub]
  change -(torusMultiplicationCLM (L := 1)) (h.raw z - _) = _
  rw [map_sub,neg_sub]
  rfl

def rawJet (v : Input) (Z : (ℕ → Ω) → Scales n) (z : Space Ω) : Field :=
  v.2.1.2.1 • retain (h.field z) +
    w.2.1.2.1 • retain ((v.1 * Real.exp w.1) • Z z.1 (h.indexScale,h.indexScale))

def initialJet (v : Input) (Z : (ℕ → Ω) → Scales n) (z : Space Ω) :=
  multiplication (v.2.1.1 • (1:Field) - h.rawJet v Z z)

#print axioms dry_value
end Position
end Critical.Shield.Prescribed
