import PaperAlignment.ShapeSolveResponse
import PaperAlignment.ShapeSolvePatch
import PaperAlignment.ShapeSolveEdge

/-! The discarded exterior of a microscopic mask is negligible uniformly along the segment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveFarOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem normalization_bound {T : ℝ} (ha : 0 ≤ A) (hx : X ≠ 0)
    (ht : ‖forward σ g X‖ ≤ T) : ‖normalization A σ g X‖ ≤ T := by
  let v := forward σ g X
  have hh : ‖-X.1‖ ≤ T := (norm_fst_le v).trans ht
  rw [norm_neg,Real.norm_eq_abs] at hh
  have hv : ‖(directionAt σ g X).2.1‖ ≤ T := (norm_fst_le v.2).trans ((norm_snd_le v).trans ht)
  rw [normalization, if_neg hx,Real.norm_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))]
  exact max_le hh ((div_le_self (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))).trans hv)

theorem physical_path_high (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M C : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      (board.room.self_of_nhds).data.g ≤ 1 →
      ∀ {X : Bloc} {H : ℝ}, X ≠ 0 →
      ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A τ), Regime C N τ →
      ∀ {i : ℕ}, i ≤ j+1 →
      let d := shapeSensor board.room board.fit board.small (upperValue board)
      Even.Capped (d.law (j+1)) 128
        (fun z => integratedPath board hj X z
          (F.grid.firstFace (Real.log (Tangent.Radii.radius N A τ i))))
        (Real.exp ((historyExponent m+53)*A)*H) := by
  filter_upwards [shape_jet_high (by decide : 0 < (128:ℕ)) W φ ψ m B,
    shape_account W φ ψ m B,shape_coord_small (W:=W) (B:=B) φ ψ m, annularGain_large 64,
    eventually_ge_atTop (1:ℝ)] with A ha hb hc hu hA F r₀ N τ M C w board hl ht X H hx hv j hj hr i hi d
  let σ := Tangent.Radii.radius N A τ 0
  let v := forward σ w.2.1.2.1 X
  let h := board.room.self_of_nhds
  let l := F.grid.firstFace (Real.log (Tangent.Radii.radius N A τ i))
  have hk : l ≤ F.grid.k := ((F.pinned r₀).scheduled board.fit board.small (hi.trans hj)).bound
  have h₁ : ‖(arcDirectionAt σ w.2.1.2.1 X).2.1‖ ≤ Real.exp (13*A)*H :=
    (norm_fst_le v.2).trans ((norm_snd_le v).trans hv)
  have h₂ : |X.1| ≤ Real.exp (13*A)*H := by
    have hh : ‖-X.1‖ ≤ Real.exp (13*A)*H := (norm_fst_le v).trans hv
    rwa [norm_neg,Real.norm_eq_abs] at hh
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h₂) (Real.exp_pos _)
  have h₃ := (ha h board.room hl hk σ X).mono (shape_cap h (hb r₀ (F.pinned r₀)) ht hh
    (arcDirectionAt σ w.2.1.2.1 X) X.1 h₁ h₂)
  have hm : d.law (j+1) ≤ (ν₀).restrict (h.safe l) := by
    change (ν₀).restrict (h.safe (F.grid.firstFace (Real.log
        (Tangent.Radii.radius N A τ (min (j+1) (Tangent.Radii.count N A τ)))))) ≤ _
    rw [min_eq_left (show j+1 ≤ Tangent.Radii.count N A τ from hj)]
    exact Measure.restrict_mono (Shot.later_safe h (board.level_le hj hi hr)) le_rfl
  have h₄ : Even.Capped (d.law (j+1)) 128 (inputJet h σ X l) (Real.exp ((historyExponent m+27)*A)*H) := by
    refine (h₃.capped.mono_measure (d.le _)).major ?_
    filter_upwards [ae_mono hm (ae_restrict_mem (h.safe_meas hk))] with z hz
    rw [Set.indicator_of_mem hz]
  have h₅ := fedValue_price board hj X hu (hc (r:=r₀) h hl _)
    (normalization_bound (zero_le_one.trans hA) hx hv) l hk
  refine (h₄.add (h₅.mono_measure (d.le _)) (by decide)).mono ?_
  rw [←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hh
  have he : Real.exp ((historyExponent m+27)*A) ≤ Real.exp ((historyExponent m+52)*A) :=
    Real.exp_le_exp.mpr (by linarith only [hA])
  rw [show (historyExponent m+53)*A = A+(historyExponent m+52)*A by ring,Real.exp_add]
  have he' : 2 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
  exact ((add_le_add he le_rfl).trans_eq (two_mul _).symm).trans
    (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le)

end ShapeGauges
end Critical.Shield.Method.Vary
end
