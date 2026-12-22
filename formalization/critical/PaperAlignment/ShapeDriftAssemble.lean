import PaperAlignment.ShapeDriftTickets
import PaperAlignment.ShapeDriftMotion
import PaperAlignment.ShapeDriftRelief
import PaperAlignment.ShapeDriftShelter
import PaperAlignment.ShapeDriftCare
import PaperAlignment.ShapeJumpGoal
import PaperAlignment.ShapeJumpWeights
import PaperAlignment.ShapeSolveWork
import PaperAlignment.ShapeSolveCalibrated
import PaperAlignment.ShapeSweepBroad
import Critical.TransitArcGreenPrefix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftAssembleOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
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
open Critical.Shape.Sweep (Broad jumpDepth)
variable {K K₀ χ : ℝ}

def DriftRestart (j f n r : ℕ) (X : Bloc) (L H : ℝ) : Prop :=
  let l := level (F.pinned r₀) N τ j
  A^(f+2+2*(4*n))*F.grid.t 0 < F.grid.t (l+1) →
    board.shapeRestarts j l (j-r) (4*(r+2)+3) 15
      (A^(r+13)*H/scaling w A (Tangent.Radii.radius N A τ 0) X) (Real.exp (L*A)) X

theorem drift_after (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (hJ : 0 < J) (broad : Broad W φ ψ m B K₀) :
    ∀ᶠ R in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ {τ M : ℝ}, 0 < τ → τ ≤ 1/5000000000 → 1 ≤ M →
    ∀ f n b r : ℕ, 2 ≤ τ*b → 4*pointLag τ n b+3 ≤ f+2+2*(4*n) →
      pointLag τ n b ≤ r → pointPower (f+2+2*(4*n)) n (pointLag τ n b) ≤ r-pointLag τ n b →
    ∀ᶠ A in atTop,
    ∀ {C : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State}
    (board : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
    Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) → board.Pulses → (F.pinned r₀).FreeLevel x →
    ∀ (h : Regime C A τ) (hg : 0 < x.2.1) (hq : x.2.1^2*A ≤ 64)
      {a b₁ : ℝ} {Y : MatrixData}, |a| ≤ A → |b₁| ≤ A → ‖Y‖ ≤ A →
    ∀ (v : Bloc) {j : ℕ} (hj : j < Tangent.Radii.count A A τ),
      board.RowSource hj.le 3 → board.RowSource (k:=j+1) hj 3 → board.PointPatterns hj x.2.1 →
      let L := frozenExponent q m.H K₀+400
      ∀ {E : Set (ℕ → Ω)}, board.FrozenSurvey (j+1) f n (256*(L+16)+1) χ
        (historyExponent m+60) E →
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let d := shapeSensor board.room board.fit board.small (upperValue board)
      let X := Match.ShapeSolve.test p a b₁ Y v
      let H := p.W j*(Readings.size z.size v + peak p (d.rows.series X))
      let t := installed_pair board.room board.fit board.small (upperValue board) (oldValue board) hj X
      X ≠ 0 → ‖forward (Tangent.Radii.radius A A τ 0) x.2.1 X‖ ≤ Real.exp (13*A)*H →
      (∀ y, eLpNorm (t.jump y) 128 (d.law (j+1)) ≤ ENNReal.ofReal (A^(-1/5:ℝ)*H/2)) →
      DriftRestart board j f n r X L H →
      (∀ y, eLpNorm (t.drift y) 128 (d.law (j+1)) ≤ ENNReal.ofReal (Sensor.reserve A H)) ∧
      (∀ p : PT, Capped (board.pointLaw (j+1)) 128 (fun z =>
        Reading.report (board.site hj.le).positive (Move.current board hj.le (k:=j+1) hj X z) p)
          (A^(1/100:ℝ)*H)) ∧
      (∀ hj' : j+1 < Tangent.Radii.count A A τ, Move.ShelterBound board hj' X (A⁻¹*H)
        (Board.overhead τ (4*(r+2)+3)+(r+13)) (L+14)) := by
  have he := historyExponent_nonneg m
  have hη : 0 ≤ historyExponent m+112 := by linarith
  obtain ⟨C₀,_,hwindow⟩ := (shapeWindow W φ ψ q.setup.pos B zero_lt_one K₀ hη).choose_spec
    (q:=q) rfl broad.window broad.localized family
  filter_upwards [eventually_gt_atTop (0:ℝ),
    drift_late_paid W φ ψ m hb family broad.jump hT hh hδ hu hgauge hJ,
    shape_calibrated_all W φ ψ m hb family broad.base broad.high hT hh hδ hu hgauge J,
    drift_slot_ready W φ ψ m hb K₀ family hT hh hδ hu broad.guard broad.screens]
    with R hR hlate hcal hslot χ hχ τ M hτ hτ' hM f n b r hsep hw hr hp
  let o := f+2+2*(4*n)
  let D := 4*(r+2)+3
  have ht : τ ≤ 1 := by linarith only [hτ']
  filter_upwards [drift_early_paid W φ ψ m hb family hT hh hδ hu hgauge hR hJ (o+62) τ M,
    drift_shelter_early (J:=J) (R:=R) W φ ψ m hb family (o+62) τ M,
    drift_shelter_late W φ ψ m B hχ (Board.overhead τ D+(r+13)),
    hlate hχ (Board.overhead τ D+(r+13)), hcal, hslot J M τ hτ ht,
    hwindow o n,drift_tickets (K:=K₀) W φ ψ m B M hτ ht f n b
      (show historyExponent m+87 ≤ historyExponent m+112 by linarith) hsep hw,
    drift_live W φ ψ m B,Move.green_old_rows W φ ψ m B M hτ ht hM,
    shapeRetention W φ ψ m B hh,shape_scalable256 W φ ψ m B,shape_account W φ ψ m B,
    count_length τ,eventual_margin τ D 1,green_exponent,eventually_ge_atTop |M|,
    eventually_ge_atTop (64:ℝ)]
    with A hearly hes hel hlate hcal hslot hwindow htkt hlive hold hret hsc hacc hlen hprice
      hex hm hA C F rₛ x board hw hv hpu hf g hg hq a b₁ Y ha hb' hy v j hj
      hrow hrow' hpat L E hrep z p d X H t hx hvel hjump hrestart
  let s := F.pinned rₛ
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hvel) (Real.exp_pos _)
  have hg' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hA,mul_le_mul_of_nonneg_right hA (sq_nonneg x.2.1)]
  have hg₀ : board.room.self_of_nhds.data.g ≤ 1 := by
    rw [Room.data,(values _ _ board.room.self_of_nhds.inside).2.1]
    exact hg'
  have ha' : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp; linarith only [s.pos]
  have hs : board.SafeCost := fun _ hi => board.free_safe hf hi
  have hc := hcal board hw hv hq hs hpu
  have ht' := hret board ha' hg₀
  obtain ⟨hl,hu'⟩ := green_radii board.fit g hτ' hj
  have hle := (le_mul_of_one_le_left (board.fit.pos hj.le).le (by norm_num : (1:ℝ) ≤ 2)).trans hl
  have hD : d.rows.D j X ≤ H := by
    have hu := board.shapeNearbyCharge g hg hq v X hj.le (k:=j) (r:=0) (by omega) le_rfl
    dsimp only at hu
    rw [pow_zero,one_mul] at hu
    exact hu
  have hprev := hold board hj hw ha' g hg (hc j hj.le) ht' hs hx hH hD hvel hpat
  have hfinish (hrare : DriftRare board hj X H (greenChoice q).κ) :=
    hlive board ha' hg₀ hx hvel hj g hl hu' (drift_from_rows board hj g hH hprev hjump hrare)
  have hprior (p' : PT) : Capped (board.pointLaw (j+1)) 128
      (fun z => Reading.report (board.site hj.le).positive (Move.current board hj.le (k:=j+1) hj X z) p')
      (A^(1/100:ℝ)*H) := by
    have hh := (hprev p').capped
    rw [drift_measure board (i:=j+1) hj,←driftEntry_lower board hj X p'] at hh
    exact hh
  let l := level s A τ j
  by_cases he₀ : (Tangent.Radii.radius A A τ j)^2 ≤ A^(o+62)*s.startTime
  · refine ⟨hfinish (hearly board hw hv hpu hs hc g hg hq ha hb' hy v hj hH hle hu' he₀),hprior,?_⟩
    intro hj' _ i hi _ hrad x' μ hμ hsize _ _ htransfer p'
    exact hes board hw hv hpu hs hc g hg hq ha hb' hy v hj hH hle hu' he₀ μ hμ hsize p'
  have hu₀ : 0 ≤ frozenExponent q m.H K₀ := frozenExponent_nonneg m K₀
  have hL : 10 ≤ L := by unfold L; linarith only [hu₀]
  have hL' : historyExponent m + 44 ≤ L := by unfold L; linarith only [frozenExponent_history m K₀]
  have hA' : 1 ≤ A := by linarith only [hA]
  have hlate' : A^62*s.startTime ≤ (Tangent.Radii.radius A A τ j)^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA' (by omega : 62 ≤ o+62)) s.startTime_pos.le).trans
      (le_of_not_ge he₀)
  have htime : A^o * F.grid.t 0 < F.grid.t (l+1) := by
    change A^o * s.grid.t 0 < s.grid.t (l+1)
    rw [s.grid.start]
    have hu := pow_le_pow_left₀ (board.fit.pos hj.le).le (board.scheduled_radius g hj.le).2.1 2
    rw [Real.sq_sqrt (s.grid.pos _).le] at hu
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA' (Nat.le_add_right o 62))
      s.startTime_pos.le) ((lt_of_not_ge he₀).trans_le hu)
  have hslots := hslot board hw hv hg' g X
  obtain ⟨ε,D',κ,L',hε,hw'⟩ := hwindow rₛ s
  have h₁ := htkt board hj hw g (board.level_inside g hj) htime hr hp hrow hrow' hε hw'
    (by linarith : historyExponent m+50 ≤ historyExponent m+60) hL' hrep hH
    (fun _ hi hk => board.shapeNearbyCharge g hg hq v X hj.le (r:=pointLag τ n b) hi hk) hslots
  have h₂ := drift_shelter (L:=L) (D:=D) (r:=r) board hj hw g ht' hs hc
    ((Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count A A τ from hj)).trans (hlen board.fit)) hm
    hL hprice hex hH hx hvel (fun _ hi hk => board.shapeNearbyCharge g hg hq v X hj.le (r:=r) hi hk)
    (hacc rₛ s) hslots.1.report (hsc board ha' hg₀ hvel) hrep (by linarith)
    ⟨hrestart htime,h₁⟩
  have hcost : 256*(L+14+2)+1 ≤ 256*(256*(L+16)+1+1+2) := by linarith only [hL]
  have hcost' : 256*(L+14+2)+1 ≤ 8*(jumpDepth m K₀).val := by
    change 256*(L+14+2)+1 ≤ 8*(256*((256*((frozenExponent q m.H K₀+400)+16)+1)+3))
    unfold L
    linarith only [hu₀]
  refine ⟨hfinish (hlate board hw hv hj g hle hu' hrep.cells hcost hcost'
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA' (by decide : 28 ≤ 62)) s.startTime_pos.le).trans hlate') hH h₂),hprior,?_⟩
  intro hj' _ i hi _ hrad x' μ hμ hsize _ _ htransfer p'
  have hi' : i ≤ j := by omega
  have hh : Tangent.Radii.radius A A τ j ≤ A^17*Tangent.Radii.radius A A τ i := by
    simpa only [Nat.add_sub_cancel] using hrad
  exact hel board hj board.sensor_signals hu' hrep.cells hcost hH hlate' h₂ i hi' hh x' μ hμ htransfer p'

end ShapeGauges
end Critical.Shield.Method.Vary
end
