import PaperAlignment.CommonSegmentFactor
import PaperAlignment.SecantStages
import Critical.RollingLaw

/-! The restoration graph is generally singular with respect to the full
product. Equality of laws is used only after projecting both samples onto
the finite tape that determines the whole parameterized operator. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}
open LinearFlow
variable {a m₀ : Coordinates.Kinetic} {t r H C R Z ξ D₀ N₀ : ℝ} {b : ℝ → State}

def chartTape (j : ℕ) := m.data W φ (record s.pos 0).i s.grid j

def chartOnTape (j : ℕ) (x : State) : Sample (Set.range (s.chartTape j)) :=
  let p := record s.pos x
  restrictSample measurable_subtype_coe (m.startAt p.i s.grid B p.c p.kinetic (Readout.reference p)
      s.rolling_good.2.1.1 j j)

theorem chartTape_eq (j : ℕ) (x : State) :
    s.chartTape j = m.data W φ (record s.pos x).i s.grid j := by
  funext z k
  rcases k with ⟨n,hk⟩
  cases n with
  | zero =>
    simp only [chartTape,Method.data,Method.entry,Resampling.field,residual,record_scale]
  | succ n => rfl

theorem chartOnTape_eq (j : ℕ) (x : State) (z : Space Ω) :
    (s.chartOnTape j x).A (Set.rangeFactorization (s.chartTape j) z) = (s.chartStage j x).A z := by
  let p := record s.pos x
  let d := m.startAt p.i s.grid B p.c p.kinetic (Readout.reference p) s.rolling_good.2.1.1 j j
  change d.A (s.chartTape j z) = _
  rw [s.chartTape_eq j x,chartStage,← s.fixed_rolling le_rfl]
  exact m.same_start W φ p.i s.grid B p.c p.kinetic (Readout.reference p)
    s.rolling_good.2.1.1 j j le_rfl z

theorem gridPhase_chart (j : ℕ) (x : State) :
    s.gridPhase j x = restrictSample (restore_measurable W) (s.chartStage j x) := by
  have he : s.chartStage j x = (s.sample x).pre j :=
    (s.rolling_sync s x le_rfl rfl).phase _ (fun l _ => congrFun (s.mesh_eq x).2.symm l)
  rw [he]
  rfl

theorem curve_full (j : ℕ) (b : ℝ → State) :
    Meter.TapeCurve (Set.rangeFactorization (s.chartTape j))
      (s.chartStage j ∘ b) (s.chartOnTape j ∘ b) :=
  fun _ _ => s.chartOnTape_eq j _ _

theorem curve_restored (j : ℕ) (b : ℝ → State) :
    Meter.TapeCurve (Set.rangeFactorization (s.chartTape j) ∘ restore W)
      (s.gridPhase j ∘ b) (s.chartOnTape j ∘ b) := by
  intro u z
  simp only [Function.comp_apply,s.gridPhase_chart]
  exact s.chartOnTape_eq j _ _

theorem segment_tape_law (j : ℕ) :
    IdentDistrib (Set.rangeFactorization (s.chartTape j) ∘ restore W)
      (Set.rangeFactorization (s.chartTape j))
      (Seed.product P : Measure (ℕ → Ω)) (supply P) :=
  image_law (m.data_measurable W φ _ _ _) (restore_measurable W)
    (m.restore_law W φ _ _ _)

theorem chart_pulse (j : ℕ) (b : ℝ → State) (t : ℝ) (a : Coordinates.Kinetic) (r : ℝ) :
    Meter.pulse (s.gridPhase j ∘ b) t a r =
      Meter.pulse (s.chartStage j ∘ b) t a r ∘ restore W := by
  funext z
  exact ((s.curve_restored j b).mark r z t a).symm.trans
    ((s.curve_full j b).mark r (restore W z) t a)

theorem chart_surjective (j : ℕ) :
    Function.Surjective (Set.rangeFactorization (s.chartTape j)) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem chart_measurable (j : ℕ) :
    Measurable (Set.rangeFactorization (s.chartTape j) ∘ restore W) :=
  (m.data_measurable W φ (record s.pos 0).i s.grid j).subtype_mk.comp (restore_measurable W)

#print axioms chart_pulse
end Gauge
end Critical.Shield.Method.Vary
