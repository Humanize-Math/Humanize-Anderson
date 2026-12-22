import PaperAlignment.ShapeSolveShift
import PaperAlignment.ShapeSolveJetCap

/-! Upper bounds for the actual shifted shape trials in every block. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveSourceOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 310000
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

open Board (Rows)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual
variable {k i l : ℕ}


open Tangent.Match
open Shot.Backheat


open Tangent.Even
theorem shape_high_source {n : ℕ} (hn : 0 < n)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M C : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      (board.room.self_of_nhds).data.g ≤ 1 →
      ∀ (hr : Regime C N τ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData},
      |a| ≤ Real.exp A → |b| ≤ Real.exp A → ‖Y‖ ≤ Real.exp A →
      ∀ (d : Sensor ν₀ N A τ) (x : Bloc) {j : ℕ}, j ≤ Tangent.Radii.count N A τ →
      let z := hr.geometry board.fit hg hq
      let p := z.budget hr.ready
      let X := Match.ShapeSolve.test p a b Y x
      let H := p.W j*(Readings.size z.size x + peak p (d.rows.series X))
      let h := board.room.self_of_nhds
      ∀ l ≤ F.grid.k, Bound ν₀ n ((h.safe l).indicator (inputJet h (Tangent.Radii.radius N A τ 0) X l))
        (Real.exp ((historyExponent m+27)*A)*H) := by
  filter_upwards [shape_jet_high hn W φ ψ m B,shape_account W φ ψ m B]
    with A ha hb F r₀ N τ M C w board hl hu hr hg hq a b Y ha' hb' hY d x j hj z p X H h l hk
  let σ := Tangent.Radii.radius N A τ 0
  let v := forward σ w.2.1.2.1 X
  have hv : ‖v‖ ≤ Real.exp (13*A)*H :=
    shape_request board hr hg hq ha' hb' hY d x hj
  have h₁ : ‖(arcDirectionAt σ w.2.1.2.1 X).2.1‖ ≤ Real.exp (13*A)*H :=
    (norm_fst_le v.2).trans ((norm_snd_le v).trans hv)
  have h₂ : |X.1| ≤ Real.exp (13*A)*H := by
    have hh : ‖-X.1‖ ≤ Real.exp (13*A)*H := (norm_fst_le v).trans hv
    rwa [norm_neg,Real.norm_eq_abs] at hh
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h₂) (Real.exp_pos _)
  have hi := ha h board.room hl hk σ X
  exact hi.mono (shape_cap h (hb r₀ (F.pinned r₀)) hu hh (arcDirectionAt σ w.2.1.2.1 X) X.1 h₁ h₂)

end ShapeGauges
end Critical.Shield.Method.Vary
