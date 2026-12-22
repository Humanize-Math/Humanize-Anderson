import PaperAlignment.ShapeSolveQuiet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePhysicalCostOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

def ShapeScalable (X : Bloc) (H D : ℝ) : Prop :=
  ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (D*A)*H ∧
  (∀ l ≤ F.grid.k, Bound ν₀ 128 (((stageRoom).safe l).indicator (inputJet (stageRoom) (rad 0) X l))
    (Real.exp (D*A)*H)) ∧
  ∀ {k} (hk : k ≤ endIndex) (l : ℕ), l ≤ F.grid.k →
    Capped ν₀ 128 (fedValue board hk X l) (Real.exp (D*A)*H)

theorem shape_scalable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      (board.room.self_of_nhds).data.g ≤ 1 →
      ∀ {X : Bloc} {H : ℝ},
      ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      ShapeScalable board X H (historyExponent m+52) := by
  filter_upwards [shape_jet_high (by decide : 0 < (128:ℕ)) W φ ψ m B,
    shape_account W φ ψ m B,shape_coord_small (W:=W) (B:=B) φ ψ m, annularGain_large 64,
    eventually_ge_atTop (1:ℝ)] with A ha hb hc hu hA F r₀ N τ M w board hl ht X H hv
  let σ := Tangent.Radii.radius N A τ 0
  let v := forward σ w.2.1.2.1 X
  let h := board.room.self_of_nhds
  have h₁ : ‖(arcDirectionAt σ w.2.1.2.1 X).2.1‖ ≤ Real.exp (13*A)*H :=
    (norm_fst_le v.2).trans ((norm_snd_le v).trans hv)
  have h₂ : |X.1| ≤ Real.exp (13*A)*H := by
    have hh : ‖-X.1‖ ≤ Real.exp (13*A)*H := (norm_fst_le v).trans hv
    rwa [norm_neg,Real.norm_eq_abs] at hh
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h₂) (Real.exp_pos _)
  have h₀ := zero_le_one.trans hA
  refine ⟨hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [historyExponent_nonneg m]) h₀)) hh),?_,?_⟩
  · intro l hk
    have h₃ := (ha h board.room hl hk σ X).mono (shape_cap h (hb r₀ (F.pinned r₀)) ht hh
      (arcDirectionAt σ w.2.1.2.1 X) X.1 h₁ h₂)
    exact h₃.mono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) h₀)) hh)
  intro k hk l hℓ
  by_cases hx : X = 0
  · subst X
    refine ⟨fun _ => 0,(Bound.constant (x := (0:ℝ)) (by simp; positivity)),?_⟩
    filter_upwards [fedValue_idle board hk l] with z hz
    simp [hz]
  exact fedValue_price board hk X hu (hc (r:=r₀) h hl _)
    (normalization_bound h₀ hx hv) l hℓ

end ShapeGauges
end Critical.Shield.Method.Vary
end
