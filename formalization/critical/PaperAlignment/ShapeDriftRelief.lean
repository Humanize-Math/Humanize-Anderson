import PaperAlignment.ShapeDriftLate
import PaperAlignment.ShapeDriftReceive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftReliefOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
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

open Shot.Backheat Room Alarm.OffBall Even.Pieces
variable {i l lo D d r f n o : ℕ} {a₁ L γ ρ : ℝ} {E : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (rad 0) X

theorem drift_shelter (hj : j < endIndex) (hw : w ∈ Plate β J A) (hr : Regime C N τ)
    (ht : board.ShapeRetention) (hs : board.SafeCost) (hcal : board.Certified)
    (hn : ((j+1:ℕ):ℝ) ≤ A) (hm : |M| ≤ A)
    (hL : 10 ≤ L) (hp : Price A D 15 ∧ Margin A τ D 1)
    (hex : ∀ {H c : ℝ}, 0 ≤ H →
      (A^(36+1))⁻¹*H + (Real.exp (c*A)*H)*Real.exp (-((c+1)*A)) ≤ (A^36)⁻¹*H)
    (hH : 0 ≤ H) (hX : X ≠ 0)
    (hf : ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hd : ∀ i, j-r ≤ i → i ≤ j → (d₀).rows.D i X ≤ A^r * H)
    (hacc : (stage).Account (Real.exp (2*A)))
    (hR : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (h₂ : ShapeScalable256 board X H (historyExponent m+52))
    {u : ℝ} (hrep : board.FrozenSurvey (j+1) f n u γ c E) (hc : historyExponent m+44 ≤ c)
    (hb : let l := indices j
      let a₁ := A^(r+13)*H/(σ₀)
      board.shapeRestarts j l (j-r) D 15 a₁ (Real.exp (L*A)) X ∧
        ∀ p : PT,
        driftTicket board hj X l (j-r) D a₁ L E (driftEntry board hj (Nat.le_succ j) X p) ∧
        driftTicket board hj X l (j-r) D a₁ L E (driftEntry board hj (i:=j+1) le_rfl X p)) :
    DriftLocalRows board hj X (sensorRadius (stage) (indices j)) H (L+14)
      (Board.overhead τ D + (r+13)) := by
  have hσ : (σ₀) ≤ Real.exp (13*A)*H := by
    change Shot.factor A (rad 0) w.2.1.2.1 X ≤ _
    rw [←board.shapeFactor_eq X]
    exact (le_abs_self _).trans (normalization_bound (stage).pos.le hX hf)
  have hl := board.level_inside hr hj
  have h := board.shapeRetainedRegister (r:=r) ht hs hj hl hw hn (fun i _ => hcal i) hm hL
    hH hf hσ hp.1 hd
  have ha₁ : (σ₀)*(A^(r+13)*H/(σ₀)) ≤ A^(r+13)*H := by
    have hh : 0 < (σ₀) := Shot.factor_pos _ _ _ _
    field_simp
  exact drift_local_rows board h hb.1 hp.2 hH hσ ha₁ hr hacc hR h₂ hf hrep hc (hex hH) hb.2

theorem drift_late_paid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : SegmentClipping W φ ψ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (hJ : 0 < J) :
    ∀ᶠ R in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ D : ℕ, ∀ᶠ A in atTop,
    ∀ {C τ M : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State}
    (board : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
    Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
    ∀ {j : ℕ} (hj : j < Tangent.Radii.count A A τ), Regime C A τ →
    Tangent.Radii.radius A A τ j ≤ Tangent.Radii.radius A A τ (j+1) →
    (Tangent.Radii.radius A A τ (j+1))^2/(Tangent.Radii.radius A A τ j)^2 ≤ A^(1/10000:ℝ) →
    ∀ {u c : ℝ},
    board.room.self_of_nhds.FrozenCells (level (F.pinned r₀) A τ (j+1)) χ u →
    256*(c+2)+1 ≤ u → 256*(c+2)+1 ≤ 8*ζ₀.val →
    A^28*(F.pinned r₀).startTime ≤ (Tangent.Radii.radius A A τ j)^2 →
    ∀ {X : Bloc} {H : ℝ}, 0 ≤ H →
    DriftLocalRows board hj X (sensorRadius (F.pinned r₀) (level (F.pinned r₀) A τ j)) H c D →
    DriftRare board hj X H (greenChoice q).κ := by
  filter_upwards [shape_late_pressure W φ ψ m hb hf hc hT hh hδ hu hg (greenChoice q),
    eventually_gt_atTop (0:ℝ)] with R hR hr
  obtain ⟨J',hL,hJJ⟩ := (hR.and (eventually_ge_atTop J)).exists
  obtain ⟨C₀,hC₀,hE⟩ := Room.segment_supply_cold W φ ψ m hb hf hT hh
    (by linarith only [hδ,q.beta]) hu hg hr (hJ.trans_le hJJ)
  intro χ hχ D
  filter_upwards [hE,hL hχ hC₀.le D,shape_green_discount W m B hχ D,
    eventually_ge_atTop (bufferPrice m (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) B),
    eventually_ge_atTop (2/χ),eventually_ge_atTop (2:ℝ)]
    with A he hs ht hB hn ha C τ M F rₛ x board hw hv j hj hreg hl hratio u c hcell hu' hζ hlate X H hH hrows
  let s := F.pinned rₛ
  have hsig := board.sensor_signals
  have hsmall : board.room.self_of_nhds.FrozenCells (level s A τ j) χ u :=
    fun l hℓ => hcell l (hℓ.trans_le (board.level_le hj (Nat.le_succ j) hreg))
  have hw' : (-A,x,0) ∈ Plate β J' A :=
    ⟨hw.1,hw.2.1,hw.2.2.toInside,hw.2.2.bound.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hJJ]) (sq_nonneg _)) (sq_nonneg _)),
      hw.2.2.clock,hw.2.2.small⟩
  have hv' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  have hρ := board.sensor_radius_small hj.le
  have hP := hs rₛ.property (he rₛ.property) board hw' (by simp) hv' hj hl hratio hsig hsmall hu' hζ hρ hlate
  have hk := board.restart_level_open hj.le
  obtain ⟨hb₀,_⟩ := late_buffer s ((Nat.zero_le _).trans_lt hk) hB (board.fit.pos hj.le) hlate
  have hχ' : 2 ≤ χ*A := (div_le_iff₀' hχ).mp hn
  have ha' : 1 ≤ A := by linarith only [ha]
  have hw₁ := board.lens_window (j:=j+1) hj hχ' ((max_le hb₀ hρ).trans
    (div_le_div_of_nonneg_right hl (by positivity)))
  have ht' := ht board hj hsig hratio hcell hu' (fun l hℓ htime => hw₁ l hℓ
    (htime.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha'
    (by decide : 1 ≤ 24)) (s.grid.pos _).le))) hP hH
  have hp := green_piece_price ha le_rfl hH
  intro p
  dsimp only
  rw [drift_measure board (i:=j+1) hj]
  exact ⟨fun u => (ht' p _ (hrows u).1).mono hp,(ht' p _ (hrows p).2).mono hp⟩

end ShapeGauges
end Critical.Shield.Method.Vary
end
