import PaperAlignment.EarlierStripScale
import PaperAlignment.PowerLensGlobal

/-! The blanket bound is fixed before sampling. The old operator is read through the actual short heat kernel at the earlier radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripReportUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {δ : ℝ}

theorem strip_row (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (hδ : 0 < δ) (p : PT) :
    let b := s.scheduled d.fit d.small hi
    d.shortRowEntry hδ hi X b.bound b.arc p z =
      Reading.shortReport (d.site hi).positive hδ (d.current hi hi X z) p := by
  intro b
  rw [shortRowEntry,d.runningRow_block hi X b]
  rfl

def stripUnit (g : TrueRule q) (A : ℝ) (n : ℕ) :=
  (stripPulse g.hκ*g.L)^2 * A^(n*7+6)

theorem strip_unit_nn (g : TrueRule q) (hA : 0 ≤ A) (n : ℕ) : 0 ≤ stripUnit g A n := by
  unfold stripUnit
  positivity

variable {d} in
theorem ColumnsAt.strip_report {hi : i ≤ endIndex} {e : s.Shot y} {g : TrueRule q}
    {z z' : ℕ → Ω} {p : PT} (h : ∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z')
    (hu : Alarm.Thermal.Slender y) (hb₀ : 4*(d.site hi).S ≤ (d.point e).S)
    (hn : (d.point e).S/(d.site hi).S ≤ A^n) (X : TangentV)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/32) :
    let b := d.site hi
    let a := d.point e
    let τ := s.scheduled d.fit d.small hi
    let T := d.current hi hi X z
    ∃ V : PT → ℂ, StripKernel p (Real.exp y) g.κ (stripUnit g A n/(Real.exp y)^8) V ∧
      ‖d.pointOld e hi X z p - ∫ u, V u * d.shortRowEntry hδ hi X τ.bound τ.arc u z ∂ν₂‖ ≤
        pulseLoss a.S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) := by
  intro b a τ T
  have ha := a.positive
  have hb := b.positive
  have hA := s.pos
  have hL := g.hL
  have hg := g.hγ
  have hr := Real.exp_pos y
  have ht := Shot.Tariff.right b
  have he : Real.exp (-(g.γ*A^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hbr : b.S ≤ (Real.exp y)^2 := by
    rw [←d.point_time e]
    change 4*b.S ≤ _ at hb₀
    linarith only [hb,hb₀]
  obtain ⟨K,hK,hh⟩ := ShellBill.strip_pair (p:=p) hb hbr hr hu.1 g.hκ hδ hδ'
    (by positivity : 0 < g.L*A^3/b.S^2) he (h p.1 (by simp)).1 (h p.2 (by simp)).1
  obtain ⟨V,hV,hv⟩ := strip_normalize hb (show 0 ≤ a.S^3*b.base^2 by positivity) hδ hK hh
  refine ⟨V,hV.raise (strip_scaled hA.le hr (d.point_time e) hb ht hn),?_⟩
  have hrw (u : PT) : d.shortRowEntry hδ hi X τ.bound τ.arc u z = Reading.shortReport b.positive hδ T u :=
    d.strip_row hi X z hδ u
  simp_rw [hrw]
  rw [d.old_pair]
  exact (hv T).trans (coeff_loss ha hb ht (norm_nonneg _))


end Board
end Gauge
end Critical.Shield.Method.Vary
end