import Critical.AnnulusHeatRow
import Critical.AnnulusPrepared
import Critical.TransitEndBound

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

namespace Shot
def constantDirection (j : ℕ) : Directions (j+1) :=
  oneSlot 0 (probeCell univ MeasurableSet.univ)

/-- Signed according to blockRow, which uses a backward noise displacement.
The normalization by the number of cells cancels the scale of the constant
physical direction. -/
def calibration (p : s.Shot y) (h : s.Room w) :=
  let j := s.grid.firstFace y
  let V := fun z => h.jointRate (coord (j+1)) j z (constantDirection j)
  ∫ z, (⟪p.noiseRow h V z e₀, e₀⟫_ℂ).re ∂ν₀

def denominator (p : s.Shot y) (h : s.Room w) :=
  if Real.exp (-(4*A)) ≤ |p.calibration h| then p.calibration h else Real.exp (-(4*A))

theorem denominator_eq (p : s.Shot y) (h : s.Room w)
    (hd : Real.exp (-(4*A)) ≤ |p.calibration h|) :
    p.denominator h = p.calibration h := if_pos hd

theorem denominator_lower (p : s.Shot y) (h : s.Room w) :
    Real.exp (-(4*A)) ≤ |p.denominator h| := by
  unfold denominator
  split
  · assumption
  exact le_abs_self _

end Shot

/-- All scales share a translation, a good set and a single raw-noise
coordinate space. No index sets, stencil weights or readings are supplied. -/
structure Board (s : Gauge W φ m B A) (w : Input) (N θ C : ℝ) where
  fit : Fit N A θ
  small : β ≤ 1/100000000
  room : ∀ᶠ u in 𝓝 w, s.Room u
  grids : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
    Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N C)
  good : Set (ℕ → Ω)
  measured : MeasurableSet good
  safe : ∀ i < Tangent.Radii.count N A θ, good ⊆ room.self_of_nhds.safe
    (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ i)))

namespace Board
variable (b : Board s w N θ C) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r" => Tangent.Radii.radius N A θ
local notation "h₀" => b.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)

def level (s : Gauge W φ m B A) (N θ : ℝ) (i : ℕ) :=
  s.grid.firstFace (Real.log ((Tangent.Radii.radius N A θ) i))

def pairs (hk : k ≤ endIndex) : GridPairs UnitTorus (Tag (lattice N A θ k) (annulus N θ)) A :=
  (b.grids hk).pairs (fun i => level s N θ i)
    (fun i => (s.scheduled b.fit b.small (i.isLt.le.trans hk)).denominator h₀)
    (fun i => (s.scheduled b.fit b.small (i.isLt.le.trans hk)).denominator_lower h₀)

abbrev Rows (Ω : Type) [MeasurableSpace Ω] (A : ℝ) := ℕ → Shot.Row Ω A

def scan (Y : Rows Ω A) (N θ : ℝ) (k : ℕ) :
    Raw.Scan Ω UnitTorus (Tag (lattice N A θ k) (annulus N θ)) A where
  G i t z := (Y i.1.1).read (place i t) z
  measured i := (Y i.1.1).measured.comp
    (((place_measured i).comp measurable_fst).prodMk measurable_snd)
  bound i t z := (Y i.1.1).bound (place i t) z

variable [StandardBorelSpace Ω] [Nonempty Ω]

def pack (hk : k ≤ endIndex) (Y : Rows Ω A) :
    (h₀).RawMotion (last) UnitTorus (Tag (lattice N A θ k) (annulus N θ)) where
  offset := ⟨volume,⟨by rw [torusVolume4]; norm_num⟩⟩
  pairs := b.pairs hk
  measures := (scan Y N θ k).readings W ((h₀).channels (last))

theorem pack_radius (hk : k ≤ endIndex) (Y : Rows Ω A)
    (i : Tag (lattice N A θ k) (annulus N θ)) :
    (b.pack hk Y).pairs.cell i = r i.1.1 ∧
    (b.pack hk Y).pairs.radius i = 16*(C*Real.log N)*r i.1.1 ∧
    (b.pack hk Y).pairs.level i = level s N θ i.1.1 := by
  have he := inv_order (i.1.1.isLt.trans_le hk)
  exact ⟨he,by change Tangent.Radii.window N C/(order N A θ i.1.1:ℝ) = _; rw [div_eq_mul_inv,he]; rfl,rfl⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
