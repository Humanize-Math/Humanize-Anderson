import PaperAlignment.ShapeDriftAssemble
import PaperAlignment.ShapeDriftSurvey
import Critical.TransitArcGreenStore
import PaperAlignment.ShapeJumpTrial
import PaperAlignment.ShapeJumpOld
import PaperAlignment.ShapeMovedPoints

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftFinishOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "PT" => UnitTorus × UnitTorus
local notation "cell₀" => shapeCell board.room board.fit board.small
open Board Even

open Shot.Backheat Room Even.Pieces Alarm.OffBall
open Critical.Shape.Sweep (Broad)
variable {K K₀ χ : ℝ}

theorem care_schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (hJ : 0 < J) (broad : Broad W φ ψ m B K₀) :
    ∀ᶠ R in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ C K : ℝ, StrongJump W φ ψ m B J R C K τ M →
      ∃ (D : ℕ) (c : ℝ), CareSchedule W φ ψ m B J R C K τ M D c := by
  let L := frozenExponent q m.H K₀+400
  let u := 256*(L+16)+1
  let c := historyExponent m+60
  have he := historyExponent_nonneg m
  have hL : historyExponent m+400 ≤ L := by
    unfold L; linarith only [frozenExponent_history m K₀]
  have hu₀ : 0 ≤ u := by unfold u; linarith only [he,hL]
  have hc : 0 ≤ c := by unfold c; linarith only [he]
  have hc' : 256*(c+11)+10 ≤ 256*((u+1)+2) := by
    unfold c u; linarith only [he,hL]
  have hη : 0 ≤ historyExponent m+112 := by linarith
  obtain ⟨C₀,_,hwindow⟩ := (shapeWindow W φ ψ q.setup.pos B zero_lt_one K₀ hη).choose_spec
    (q:=q) rfl broad.window broad.localized family
  filter_upwards [drift_after W φ ψ m hb family hT hh hδ hu hgauge hJ broad,
    shape_paired_rows W φ ψ m hb family K₀ broad.width broad.localized broad.guard
      broad.screens broad.bump hT hh hδ hu,
    shape_frozen_survey W φ ψ m hb family broad.survey hu₀ hc le_rfl hc' hT hh hδ hu,
    drift_slot_ready W φ ψ m hb K₀ family hT hh hδ hu broad.guard broad.screens]
    with R ha hp hs hslot τ hτ ht
  obtain ⟨χ,hχ,n,hn,hv⟩ := hs J
  let b := ⌈2/τ⌉₊
  let lag := pointLag τ n b
  let f := slotOfferWidth τ n b + slotDepth τ n b + 4*lag+3
  let width := f+2+2*(4*n)
  let r := restartPower τ n b width + 1 + lag + pointPower width n lag + 4
  have hb' : 2 ≤ τ*b := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  have hf : 4*lag+3 ≤ width := by unfold width f;omega
  have ht' : τ ≤ 1 := by linarith only [ht]
  filter_upwards [hp J hτ (by linarith only [ht]),eventually_ge_atTop (1:ℝ)] with M hrows hM C K hjump
  refine ⟨Board.overhead τ (4*(r+2)+3)+(r+13),L+14,?_⟩
  filter_upwards [ha hχ hτ ht hM f n b r hb' hf (by unfold r lag;omega)
      (by unfold r width lag;omega), hrows, hv f, hslot J M τ hτ ht',
    shapeTrialRestarts W φ ψ m B M τ hh, work_box W φ ψ m B J hu K,
    count_length τ,eventually_ge_atTop (64:ℝ),hjump,shapePulseOld W φ ψ m B M τ K₀ n b hb' f,
    hwindow width n]
    with A ha hrows hv hslot hrest hbox hlen hA hjump hold hwindow F rₛ x d g hg hq hsup hfree hx hw ht₀ hpu hgood
  let s := F.pinned rₛ
  have hg' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hA,mul_le_mul_of_nonneg_right hA (sq_nonneg x.2.1)]
  obtain ⟨hrow,hpat⟩ := hrows d hg.le hg' hw ht₀
  have hJ' := hjump d g hg hq hsup hfree hx hw ht₀ hpu hgood
  intro a b₁ Y hcen hinn v X j hj H hvel
  intro t hX
  obtain ⟨h₁,h₂,h₃⟩ := hbox d hw hq hfree hpu hcen
  have hrep := hv d hw ht₀ (k:=j+1) hj
  refine ha d hw ht₀ hpu hfree g hg hq h₁ h₂ h₃ v hj (hrow j hj.le) (hrow (j+1) hj)
    (hpat j hj) hrep hX hvel (hJ' a b₁ Y hcen hinn v j hj hvel hX) ?_
  intro hl
  let l := Board.level s A τ j
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hvel) (Real.exp_pos _)
  have hsafe : d.SafeCost := fun _ hi => d.free_safe hfree hi
  have hs₀ : d.SourceRows j 3 := by
    intro k _ _ hk
    exact ⟨(sensor_jets W (segment φ ψ rₛ.val rₛ.property) m B d.room.self_of_nhds (s.scheduled d.fit d.small hk.le).bound).2.2 _,hrow k hk.le⟩
  have hlag : (j:ℝ) ≤ A := (Nat.cast_le.mpr hj.le).trans (hlen d.fit)
  have hne : forward (Tangent.Radii.radius A A τ 0) x.2.1 X ≠ 0 := by
    have hσ := d.fit.pos (Nat.zero_le _)
    have hρ : ∀ X : Bloc, forward (Tangent.Radii.radius A A τ 0) x.2.1 X = 0 ↔ X = 0 := by
      rintro ⟨a,b,t,U⟩
      simp [forward,div_eq_zero_iff,hσ.ne',hg.ne',Prod.ext_iff]
    exact mt (hρ _).mp hX
  have hr₀ := @hrest A C J F rₛ (-A,x,0) d j l 3 (4*(r+2)+3) r (L+15) X H hj hw hg' g hsafe hlag hH hvel
    (fun _ hi hk => d.shapeNearbyCharge g hg hq v X hj.le (r:=r) hi hk)
    hne hs₀ (by omega) (by unfold r; omega) (by linarith only [hL])
  dsimp only at hr₀
  rw [add_sub_cancel_right] at hr₀
  apply hr₀
  have hline : d.SensorLine := ⟨fun _ hl => d.room.self_of_nhds.rate_sensor hl,
    fun l hl => d.room.self_of_nhds.contact_sensor hl.le (s.grid.arc_right l)⟩
  have hslot' := hslot d hw ht₀ hg' g X
  obtain ⟨ε,D,κ,o,hε,hw'⟩ := hwindow rₛ s
  have hu' : L+15 ≤ u := by unfold u; linarith only [he,hL]
  exact hold d (a:=r) (u:=L+15) (c:=c) hj d.sensor_signals hline g hslot' hH
    (fun _ hi hk => d.shapeNearbyCharge g hg hq v X hj.le (r:=slotLag τ n b+depth τ) hi hk)
    (d.level_inside g hj) hl (by unfold f; omega) (by unfold f; omega)
    (by unfold r width; omega) (by linarith only [hL]) le_rfl (d.frozen_smaller hrep hu') hε hw'

theorem drift_schedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (hJ : 0 < J) (broad : Broad W φ ψ m B K₀) :
    ∀ᶠ R in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ C K : ℝ, StrongJump W φ ψ m B J R C K τ M →
      Schedule W φ ψ m .drift B J R C K τ M 0 0 := by
  filter_upwards [care_schedule W φ ψ m hb family hT hh hδ hu hgauge hJ broad] with R ha τ hτ hτ'
  filter_upwards [ha hτ hτ'] with M hm C K hj
  obtain ⟨D,c,h⟩ := hm C K hj
  exact h.drift

end ShapeGauges
end Critical.Shield.Method.Vary
end
