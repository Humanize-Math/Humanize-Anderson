import PaperAlignment.ShapeMovedSpan
import PaperAlignment.ShapeDriftParallel
import Critical.AnnulusFreeRareWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedWindowOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedWindowSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedWindowBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric
local instance movedWindowVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

local notation "R₀" => 2*A^11*rad j

def WindowDistant (hj : j < endIndex) (X : Bloc) : Prop :=
  ∀ p : PT, A^2*rad j < dist p.1 p.2 →
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp (-40*A)) ∧ ∀ᵐ z ∂ν₀,
      z ∈ ((stageRoom).safe (level (stage) N τ j)) → ‖Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z) p‖ ≤
        Shot.factor A (rₓ) w.2.1.2.1 X * ‖Z z‖

private theorem fee_exponent {f : ℝ} (hA : 64 ≤ A) (hh : 0 ≤ H)
    (hf : f ≤ Real.exp (8*A)*H) :
    f*(Real.exp (-40*A)+Real.exp (-40*A)) ≤ Real.exp (-31*A)*H := by
  have h₂ : 2 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
  rw [←two_mul]
  calc
    _ ≤ Real.exp (8*A)*H*(Real.exp A*Real.exp (-40*A)) := by gcongr
    _ = _ := by
      rw [mul_right_comm _ H,←Real.exp_add,←Real.exp_add]
      congr 2
      ring

theorem window_touch (hj : j < endIndex) (x : UnitTorus)
    (hA : 64 ≤ A) (hh : 0 ≤ H)
    (hp : board.driftProximity hj.le X (R₀) (Real.exp (-40*A))) (hd : WindowDistant board hj X)
    (hc : (Shot.factor A (rₓ) w.2.1.2.1 X) ≤ Real.exp (8*A)*H)
    (p : PT) (hx : dist p.1 x < rad j/2) :
    let a := (OffBall.rawInfo W (closedBall x (R₀))).le
    Capped ((Twin.law (ν₀) a).restrict (((stageRoom).safe (level (stage) N τ j)) ×ˢ ((stageRoom).safe (level (stage) N τ j)))) 2 (fun z =>
      Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.1) p -
      Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.2) p) (Real.exp (-31*A)*H) := by
  intro a
  have hf := Twin.first (ν₀) a
  have hg := Twin.second (ν₀) a
  have hm : MeasurableSet ((stageRoom).safe (level (stage) N τ j)) := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  have hz := ae_restrict_mem (μ:=Twin.law (ν₀) a) (hm.prod hm)
  have hf₀ := Shot.factor_pos A (rₓ) w.2.1.2.1 X
  have hb := fee_exponent hA hh hc
  rcases le_or_gt (dist p.2 x) ((R₀)/4) with hn|hn
  · obtain ⟨Z,hZ,hz'⟩ := hp p x hn
    have hu : (Shot.factor A (rₓ) w.2.1.2.1 X)*Real.exp (-40*A) ≤ Real.exp (-31*A)*H :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hf₀.le).trans hb
    have hz₀ : Bound (Twin.law (ν₀) a) 2 Z (Real.exp (-40*A)) :=
      hZ.limit (by decide)
    refine (((hz₀.mono_measure Measure.restrict_le_self).capped.weighted hf₀.le ?_).mono hu)
    filter_upwards [hz,ae_restrict_of_ae (μ:=Twin.law (ν₀) a) hz'] with z h h'
    exact h' h.1 h.2
  have hh' : A^2*rad j < dist p.1 p.2 := by
    have hr := board.fit.pos hj.le
    have h₀' := dist_triangle p.2 p.1 x
    rw [dist_comm p.2 p.1] at h₀'
    have h₁ : 4*A^2 ≤ A^11 := by
      rw [show (11:ℕ) = 9+2 by decide,pow_add]
      gcongr
      exact (by linarith only [hA] : 4 ≤ A).trans (le_self_pow₀ (by linarith) (by decide))
    have h₂ := mul_le_mul_of_nonneg_right h₁ hr.le
    have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith only [hA] : 1 ≤ A) (n:=2)) hr.le
    linarith only [hr,h₀',h₂,h₃,hx,hn]
  obtain ⟨Z,hZ,hz'⟩ := hd p hh'
  have hu := ((((hZ.lift _ hf).norm.add (hZ.lift _ hg).norm (by decide)).limit
    (by decide : 2 ≤ 128)).mono_measure (Measure.restrict_le_self (s:=((stageRoom).safe (level (stage) N τ j)) ×ˢ ((stageRoom).safe (level (stage) N τ j)))))
  refine (hu.capped.weighted hf₀.le ?_).mono hb
  filter_upwards [hz,ae_restrict_of_ae (hf.quasiMeasurePreserving.ae hz'),
    ae_restrict_of_ae (hg.quasiMeasurePreserving.ae hz')] with z h h₁ h₂
  refine (norm_sub_le _ _).trans ((add_le_add (h₁ h.1) (h₂ h.2)).trans_eq ?_)
  change (Shot.factor A (rₓ) w.2.1.2.1 X)*‖Z z.1‖ + (Shot.factor A (rₓ) w.2.1.2.1 X)*‖Z z.2‖ = (Shot.factor A (rₓ) w.2.1.2.1 X)*‖‖Z z.1‖ + ‖Z z.2‖‖
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖Z z.1‖ + ‖Z z.2‖),mul_add]

theorem span_far (hj : j < endIndex) (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (t : UnitTorus) (hb : board.RowBudget) (hm : Payment board)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 16384 ≤ N) (hc : cellPrice N M ≤ N) (hl : M*Real.log N ≤ N)
    (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (hμ : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hw : board.driftProximity hj.le X (R₀) (Real.exp (-40*A))) (hd : WindowDistant board hj X)
    (hσ : (Shot.factor A (rₓ) w.2.1.2.1 X) ≤ Real.exp (8*A)*H) :
    ∀ (h : ∀ s, (OffBall.regions W).info s ≤ (inferInstance : MeasurableSpace (ℕ → Ω))) (i j' : C₁),
    N^12 < FreeSum.separation t i j' →
    Bound (refreshed (OffBall.regions W) (tile t i) (tile t j') h) 2
      (fun z => gapSource board hj X (board.exactView hj hp) t i z.1 - gapSource board hj X (board.exactView hj hp) t i z.2)
      (Real.exp (-14*A)*H) := by
  intro h i j' hj'
  have hr := board.fit.pos hj.le
  have ha := board.fit.low
  have ha' := board.fit.high
  have hn' : 0 < N := by linarith
  have hu : 16*(M*Real.log N)/(ord:ℝ) ≤ R₀ := by
    rw [div_eq_mul_inv,inv_order hj]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    have hu := mul_le_mul_of_nonneg_right ((by linarith only [hn,ha] : 8 ≤ A).trans (le_self_pow₀ (by linarith only [hn,ha]) (by decide : (10:ℕ) ≠ 0))) (stage).pos.le
    rw [show (11:ℕ) = 10 + 1 by decide,pow_add,pow_one]
    linarith only [hu,hl,ha]
  have hv : (R₀) < dist (tile t i) (tile t j')/3 := by
    unfold FreeSum.separation at hj'
    rw [one_div, inv_order hj] at hj'
    have h₁ := (lt_div_iff₀ hr).mp hj'
    have h₂ := pow_le_pow_left₀ (stage).pos.le ha' 11
    rw [mul_pow] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hn (show 0 ≤ N^11 by positivity)
    have h₄ : 6*A^11 ≤ N^12 := by
      rw [show (12:ℕ) = 11 + 1 by decide,pow_add,pow_one]
      linarith only [h₂,h₃,pow_nonneg hn'.le 11]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₄ hr.le]
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hN : 64 ≤ N := by linarith
  exact span_window board hj hp t i hu hv hb hm hh hf hN hc hord hμ
    (window_touch board hj (tile t i) (hN.trans ha) hh' hw hd hσ)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end