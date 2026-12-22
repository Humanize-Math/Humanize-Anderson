import Critical.AnnulusAtlasSilent
import Critical.AnnulusFourthGrid

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRawGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

namespace Room

variable (h : s.Room w)
local instance annularRawGridSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularRawGridBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local

structure RawMotion (h : s.Room w) (j : ℕ) (Γ I : Type) [MeasurableSpace Γ] where
  offset : ProbabilityMeasure Γ
  pairs : GridPairs Γ I A
  measures : Raw.Readings (h.channels j) Γ I A

namespace RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.RawMotion j Γ I)

def perturb : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1)) :=
  d.measures.motion W (d.pairs.stencil j)

def response : ℕ → (ℕ → Ω) → Operator :=
  h.jointResponse (coord (j+1)) d.perturb (d.offset : Measure Γ)


def off (l : ℕ) := ∀ p ∈ d.pairs.active, d.pairs.level p.1 < l

theorem silent (ha : 1 ≤ A) {l : ℕ} (hl : d.off l) :
    ∀ᵐ z ∂ν₀, coord (j+1) l (d.perturb.average (d.offset : Measure Γ) z) = 0 :=
  d.measures.silent W (d.pairs.stencil j) ha (d.pairs.after _ _ hl)

theorem measured : AEStronglyMeasurable (d.perturb.average (d.offset : Measure Γ)) ν₀ :=
  ((d.measures.measured_raw W (d.pairs.stencil j)).aestronglyMeasurable
    (μ:=(ν₀).prod (d.offset : Measure Γ))).integral_prod_right'

theorem strong {l : ℕ} (hl : l ≤ s.grid.k) :
    AEStronglyMeasurable (d.response l) ((ν₀).restrict (h.safe l)) :=
  h.derivative_meas (coord (j+1)) hl d.measured

theorem moment {k : ℕ} (hk : k ≠ 0) {l : ℕ} (hl : l ≤ s.grid.k) :
    MemLp (d.response l) k ((ν₀).restrict (h.safe l)) := by
  have he : MemLp (d.perturb.average (d.offset : Measure Γ)) k ν₀ :=
    d.measures.moment W (d.pairs.stencil j) hk
  apply (he.restrict (h.safe l)).of_le_mul
    (c:=(motionBudget s:ℝ) * ‖h.combined (coord (j+1)) l‖) (d.strong hl)
  filter_upwards with z
  exact ((h.jointRate (coord (j+1)) l z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.jointRate_bound (coord (j+1)) hl z) (norm_nonneg _))

def endBlock (p : s.Shot y) (h : s.Room w) (a : ℝ)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (D : Tangent.Match.Velocity Lifts.MatrixData → h.RawMotion (s.grid.firstFace y) Γ I) :
    Gauge.EndBlock p h a :=
  Gauge.EndBlock.ofMotion p h hw a (fun X => (D X).response (s.grid.firstFace y))
    (fun X => by simpa using (D X).moment (by decide : (128:ℕ) ≠ 0) p.bound)

theorem swirls (ha : 1 ≤ A) :
    Nonempty (h.Swirls (coord (j+1)) d.perturb (d.offset : Measure Γ) j) := by
  obtain ⟨c,hc,hv⟩ := d.measures.pack W (d.pairs.stencil j) (ρ:=(d.offset : Measure Γ)) ha
  exact ⟨c,hc,hv⟩

attribute [local instance] dual

theorem transport (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (h : s.Room w) (p : s.Shot y), h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion (s.grid.firstFace y) Γ I),
        p.Transport h (d.response (s.grid.firstFace y)) ∧
        p.FixedTransport h (d.response (s.grid.firstFace y)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),coord_small (W:=W) (B:=B) φ m] with A ha hg
  intro s w y h p he Γ I _ d
  obtain ⟨r⟩ := d.swirls ha
  exact r.transports p (hg h he _)

end RawMotion
end Room
end Gauge
end Critical.Shield.Method.Vary

