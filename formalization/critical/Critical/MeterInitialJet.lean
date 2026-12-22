import Critical.MeterNoiseChord
import Critical.MeterHistory

/-! Initial samples on the event that the potential is strictly below
the cutoff. There the physical bounded part is a multiplication
operator with a linear dependence on mass and field. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

open RollingNoise.Six

abbrev Scales (A : ℝ) := Surface (Real.exp (-(A+2)))
abbrev Field := C(UnitTorus,ℂ)
def retain : Field →L[ℝ] Field :=
  (Complex.ofRealCLM.comp Complex.reCLM).compLeftContinuousCompact UnitTorus

def multiplication : Field →L[ℝ] UnitTorusOperator :=
  (torusMultiplicationCLM (L := 1)).restrictScalars ℝ

theorem retain_apply (f : Field) (x : UnitTorus) : retain f x = ((f x).re:ℂ) := rfl

theorem retain_scaled (g : ℝ) (f : Field) (x : UnitTorus) :
    (g • retain f) x = ((g * (f x).re : ℝ) : ℂ) := by
  rw [ContinuousMap.smul_apply,Complex.real_smul,retain_apply,Complex.ofReal_mul]

def bare (c : ℝ) (f : Field) := multiplication ((c-1) • (1:Field) - f)

namespace Room
variable (h : s.Room w)

def noise (z : ℕ → Ω) : Field := φ.sample (Seed.copy W 0) h.data.i.ε z

def raw (z : ℕ → Ω) : Field := w.2.1.2.1 • retain (h.noise z)

def Dry (z : ℕ → Ω) := ‖h.raw z‖ < B/h.data.i.ε^2

theorem raw_apply (z : ℕ → Ω) (x : UnitTorus) :
    h.raw z x = ((coupling h.data.i.strength h.data.i.ε * (h.noise z x).re : ℝ) : ℂ) := by
  rw [raw,retain_scaled]
  change _ = ((h.data.g * (h.noise z x).re : ℝ) : ℂ)
  rw [data,(values h.pos w.2.1 h.inside).2.1]

theorem dry_iff (z : ℕ → Ω) :
    h.Dry z ↔ ∀ x, |coupling h.data.i.strength h.data.i.ε * (h.noise z x).re| <
      B/h.data.i.ε^2 := by
  rw [Dry,ContinuousMap.norm_lt_iff _ (div_pos (s.start 0).hb
    (sq_pos_of_pos h.data.i.positive))]
  simp only [h.raw_apply,Complex.norm_real,Real.norm_eq_abs]

theorem dry_value {z : ℕ → Ω} (hz : h.Dry z) :
    s.potentialAt 0 w z = bare w.2.1.1 (h.raw z) := by
  have he : clampedPotential B h.data.i.strength h.data.i.ε (h.noise z) = h.raw z := by
    rw [(clampedPotential_eq_iff (s.start 0).hb.le _).mpr
      (fun x => ((h.dry_iff z).mp hz x).le)]
    exact ContinuousMap.ext fun x => (h.raw_apply z x).symm
  have hc : ContinuousMap.const UnitTorus ((h.data.c-1:ℝ):ℂ) =
      (w.2.1.1-1) • (1:Field) := by
    refine ContinuousMap.ext fun x => ?_
    rw [ContinuousMap.const_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      Complex.real_smul,mul_one,data,(values _ _ h.inside).1]
  rw [h.potential]
  change -initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1)
    (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z)) = _
  rw [restore_field,initialEffectivePotential,show φ.sample (Seed.copy W 0) h.data.i.ε z =
    h.noise z from rfl,he,hc,bare,map_sub]
  change -(torusMultiplicationCLM (L := 1)) (h.raw z - _) = _
  rw [map_sub,neg_sub]
  rfl

def rawJet (v : Input) (Z : (ℕ → Ω) → Scales A) (z : ℕ → Ω) : Field :=
  v.2.1.2.1 • retain (h.noise z) +
    w.2.1.2.1 • retain ((v.1 * Real.exp w.1) • Z z (h.indexScale,h.indexScale))

def initialJet (v : Input) (Z : (ℕ → Ω) → Scales A) (z : ℕ → Ω) :=
  multiplication (v.2.1.1 • (1:Field) - h.rawJet v Z z)

end Room
end Gauge
end Critical.Shield.Method.Vary
