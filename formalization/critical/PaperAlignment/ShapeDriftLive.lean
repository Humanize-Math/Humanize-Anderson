import PaperAlignment.ShapeDriftCoarse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftLiveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall

theorem drift_live (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A τ M C : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      board.room.self_of_nhds.data.g ≤ 1 →
      ∀ {X : Bloc} {H : ℝ}, X ≠ 0 →
      ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A τ), Regime C N τ →
      2*Tangent.Radii.radius N A τ j ≤ Tangent.Radii.radius N A τ (j+1) →
      (Tangent.Radii.radius N A τ (j+1))^2/(Tangent.Radii.radius N A τ j)^2 ≤ N^(1/10000:ℝ) →
      DriftReadings board hj X H (greenChoice q).κ →
      ∀ x : PT, eLpNorm ((installed_pair board.room board.fit board.small (upperValue board)
        (oldValue board) hj X).drift x) 128
        ((shapeSensor board.room board.fit board.small (upperValue board)).law (j+1)) ≤
        ENNReal.ofReal (Sensor.reserve N H) := by
  let c := historyExponent m+53+12
  have hc : 0 ≤ c := by unfold c; linarith only [historyExponent_nonneg m]
  let g := greenChoice q
  obtain ⟨D,γ,hD,hγ,hw⟩ := Room.warm_half_legs q
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| (shape_account W φ ψ m B).and
    ((Green.tiny_bill c hγ D).and (Real.tendsto_exp_atTop.eventually
      ((eventually_ge_atTop (1/β)).and (eventually_ge_atTop (4/β^2)))))
  obtain ⟨U,hU⟩ := eventually_atTop.1 (physical_path_high W φ ψ m B)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,eventually_ge_atTop (800:ℝ),
    Green.ready g] with N hn hn' hl hg
  intro A τ M C w F r₀ board ht hsmall X H hx hv j hj hr h₁ h₂ h x
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  obtain ⟨hs,ht',hf,hf'⟩ := hT A (hn.trans board.fit.low)
  have hacc := hs r₀ (F.pinned r₀)
  have hhigh := hU A (hn'.trans board.fit.low) board ht hsmall hx hv hj hr (i:=j) (Nat.le_succ j)
  have hco := drift_high board hj hr hacc hf' hH hv hhigh
  refine drift_paid board hj hr hH h₁ h₂ hl g hg h
    (Green.allowance_le hc (F.pinned r₀).pos.le) (Real.exp_pos _).le
    (Green.allowance_pay hH hg.1 board.fit.low le_rfl) hco ?_ x
  intro p
  filter_upwards [ae_restrict_mem (board.greenFailure_meas hj g.κ p).compl] with z hz
  have h₃ := (le_mul_of_one_le_left (board.fit.pos hj.le).le (by norm_num : (1:ℝ) ≤ 2)).trans h₁
  refine board.green_clear g hj hr hacc hf hg.1 hc h₃ hD.le ht' ?_ hz
  intro z' x'
  let u := (F.pinned r₀).scheduled board.fit board.small (j:=j+1) hj
  have hh := board.green_slender (k:=j+1) hl hj
  change Alarm.Thermal.Slender (- -Real.log (Tangent.Radii.radius N A τ (j+1))) at hh
  rw [neg_neg] at hh
  exact hw board.room.self_of_nhds u.bound u.arc hh z' x'

end ShapeGauges
end Critical.Shield.Method.Vary
end
