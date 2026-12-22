import PaperAlignment.PowerLensMixtureLaw
import PaperAlignment.PowerLensLaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensIncomingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Even.Pieces Metric
local notation "ell" => M*Real.log N

local notation "ord" => Tangent.Radii.order N A θ j
local notation "C₁" => FreeSum.Cell (ord)
variable {δ : ℝ} (hδ : 0 < δ)


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

theorem probe_window (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    {u : UnitTorus} (hu : dist u (tile t i) ≤ 2*((ell)*rad j)) :
    sourceInfo W (level s N θ j) u (8*(ell)*rad j) ≤ rawFill ν₀ (d.localRead hj t i) := by
  let g := d.pairs (k:=j+1) hj
  let p := d.rowTag hj i
  have hmatch := Window.matches W ((h₀).channels (endLevel))
    (tube_open (endLevel) (g.level p) (g.center p t) (g.width p))
  have hl : level s N θ j ≤ endLevel := by
    exact s.grid.first_le ((d.radius_upper hj.le).trans (by
      rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
      exact (s.endShot d.fit d.small).arc.2))
  have hw : 0 < 16*(ell) := (d.grids (k:=j+1) hj).width
  have hr := d.fit.pos hj.le
  have he : 0 < (ell)*rad j := mul_pos (by linarith only [hw]) hr
  refine sourceInfo_le hmatch ?_
  intro l h
  have he' : l < (endLevel)+1 := Nat.lt_succ_of_le (h.trans hl)
  change closedBall u (8*(ell)*rad j) ⊆
    (tube (endLevel) (level s N θ j) (tile t i) (16*(ell)/(ord:ℝ))).parts l
  simp only [Window.parts,dif_pos he',tube,if_pos h,div_eq_mul_inv,inv_order hj]
  intro y hy
  exact mem_ball.mpr (by linarith only [mem_closedBall.mp hy,hu,dist_triangle y u (tile t i),he])


def shortEntry (hj : j < endIndex) (X : TangentV) (p : PT) (z : ℕ → Ω) :=
  Reading.shortReport (d.site hj.le).positive hδ (d.current hj.le hj.le X z) p

def shortPeak (hj : j < endIndex) (X : TangentV) : ℝ≥0∞ :=
  ⨆ p, eLpNorm (d.shortEntry hδ hj X p) 128 ν₀

/-- Incoming kernels use time δ times the current squared radius, exactly
the heat fraction used for the outgoing free kernel. -/
structure ShortIncoming (hδ : 0 < δ) (hj : j < endIndex) (X : TangentV) (C c K₁ H E : ℝ) : Prop where
  size : ∀ p : PT, Bound ν₀ 128 (d.shortEntry hδ hj X p) (N^C*H)
  far : ∀ a : ℝ, 0 < a → ∀ p : PT, a*rad j < dist p.1 p.2 →
    Bound ν₀ 128 (d.shortEntry hδ hj X p)
      (C*N^C*Real.exp (-c*a)*H + Real.exp (-K₁*N)*E)
  approx : ∀ a : ℝ, 0 < a → ∀ p : PT, dist p.1 p.2 ≤ (a/8)*rad j →
    ∃ Y : (ℕ → Ω) → ℂ, Measurable[sourceInfo W (level s N θ j) p.1 (a*rad j)] Y ∧
      Bound ν₀ 128 (fun z => d.shortEntry hδ hj X p z - Y z)
        (C*N^C*Real.exp (-c*a)*H + Real.exp (-K₁*N)*E)


theorem short_peak {K₁ E : ℝ} (hj : j < endIndex)
    (hu : δ < 1/100) (h : d.ShortIncoming hδ hj X C c K₁ H E) :
    d.shortPeak hδ hj X ≠ ⊤ ∧ d.sourcePeak hj X ≤ d.shortPeak hδ hj X := by
  have he : d.shortPeak hδ hj X ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b:=ENNReal.ofReal (N^C*H)) ?_ ENNReal.ofReal_lt_top)
    exact iSup_le fun p => by simpa only [Nat.cast_ofNat] using (h.size p).upper
  have hy (q : PT) : Bound ν₀ 128 (d.shortEntry hδ hj X q) (d.shortPeak hδ hj X).toReal := by
    refine ⟨ENNReal.toReal_nonneg,(h.size q).measured,?_⟩
    rw [ENNReal.ofReal_toReal he,Nat.cast_ofNat]
    exact le_iSup (fun p => eLpNorm (d.shortEntry hδ hj X p) 128 ν₀) q
  refine ⟨he,iSup_le fun p => ?_⟩
  have hm₀ := Probe.monotone (d.site hj.le).positive hδ hu
    (d.current_global_meas hj.le hj.le X) p hy
  have hv := hm₀.upper
  rw [ENNReal.ofReal_toReal he,Nat.cast_ofNat] at hv
  exact hv

theorem short_peak_cost {K₁ E : ℝ} (hj : j < endIndex)
    (hu : δ < 1/100) (h : d.ShortIncoming hδ hj X C c K₁ H E) (g : ℝ) :
    d.propagationCost X j g ≤
      (N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.shortPeak hδ hj X).toReal + |d.physicalReadings.b j X|/g) := by
  obtain ⟨hf,he⟩ := d.short_peak hδ hj hu h
  have hs : d.sourcePeak hj X ≠ ⊤ := ne_of_lt (he.trans_lt (lt_top_iff_ne_top.mpr hf))
  have hn := zero_lt_one.trans d.fit.positive
  refine (d.peak_cost hj X hs g).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf he) (by positivity)) le_rfl) (by positivity)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
