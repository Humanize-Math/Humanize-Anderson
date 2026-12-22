import PaperAlignment.ShapeSolveAgenda

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePhysicalCostHighOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem row_ceiling256 (Y : Shot.Row Ω A) (t : UnitTorus) :
    Even.Bound ν₀ 256 (Y.read t) (Real.exp (10*A)) := by
  have hm : Measurable (Y.read t) := Y.measured.comp (measurable_const.prodMk measurable_id)
  refine ⟨(Real.exp_pos _).le,hm.aestronglyMeasurable,?_⟩
  have he : ∀ᵐ z ∂ν₀, ‖Y.read t z‖ ≤ Real.exp (10*A) :=
    .of_forall fun z => by rw [Real.norm_eq_abs]; exact Y.bound t z
  simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
    (eLpNorm_le_of_ae_bound (p:=((256:ℕ):ℝ≥0∞)) he)

theorem fedValue_cap256 {k : ℕ} (hk : k ≤ endIndex) (X : Bloc) (hc : 0 ≤ C)
    (hg : ∀ l ≤ F.grid.k, (Room.motionBudget (stage):ℝ)*
      ‖(stageRoom).combined (coord (endLevel+1)) l‖ ≤ C)
    (l : ℕ) (hl : l ≤ F.grid.k) :
    Even.Capped ν₀ 256 (fedValue board hk X l)
      (‖scanScale X‖*C*(annularGain A 128*Real.exp (10*A))) := by
  let c := scanScale X
  let u := shapeMotion board hk X
  let b := Board.scan (motionRows board X k) N τ k
  have he : Even.Bound ν₀ 256 (u.perturb.average (u.offset : Measure UnitTorus))
      (annularGain A 128*Real.exp (10*A)) :=
    b.average_even W ((stageRoom).channels (endLevel)) (ρ:=(u.offset:Measure UnitTorus))
      (u.pairs.stencil (endLevel)) (by decide:(128:ℕ)≠0) (Real.exp_pos _).le
      (fun i t => row_ceiling256 (motionRows board X k i.1.1) (place i t))
  have hr : ∀ᵐ z ∂ν₀, ‖fedValue board hk X l z‖ ≤
      ‖c‖*C*‖u.perturb.average (u.offset : Measure UnitTorus) z‖ := by
    refine .of_forall fun z => ?_
    change ‖c • u.response l z‖ ≤ _
    rw [_root_.norm_smul c (u.response l z),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((((stageRoom).jointRate (coord (endLevel+1)) l z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (((stageRoom).jointRate_bound (coord (endLevel+1)) hl z).trans (hg l hl))
        (norm_nonneg _))) (norm_nonneg _)
  exact he.capped.weighted (mul_nonneg (norm_nonneg _) hc) hr

theorem fedValue_price256 {k : ℕ} (hk : k ≤ endIndex) (X : Bloc)
    (hu : annularGain A 128 ≤ Real.exp (13*A))
    (hg : ∀ l ≤ F.grid.k, (Room.motionBudget (stage):ℝ)*
      ‖(stageRoom).combined (coord (endLevel+1)) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (hr : ‖scanScale X‖ ≤ Real.exp (13*A)*H)
    (l : ℕ) (hl : l ≤ F.grid.k) :
    Even.Capped ν₀ 256 (fedValue board hk X l)
      (Real.exp ((historyExponent m+52)*A)*H) := by
  have hc : 0 ≤ (β/2)^2 * Shot.speed m A := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hb : (β/2)^2 ≤ 1 := by nlinarith only [board.small,q.beta]
  have hx : (β/2)^2 * Shot.speed m A ≤ Shot.speed m A :=
    mul_le_of_le_one_left (Real.exp_pos _).le hb
  refine (fedValue_cap256 board hk X hc hg l hl).mono ?_
  refine (mul_le_mul (mul_le_mul hr hx hc ((norm_nonneg _).trans hr))
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    (mul_nonneg (annularGain_nn _ _) (Real.exp_pos _).le)
    (mul_nonneg ((norm_nonneg _).trans hr) (Real.exp_pos _).le)).trans_eq ?_
  unfold Shot.speed
  rw [mul_right_comm _ H,mul_right_comm _ H,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  ring_nf


open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

def ShapeScalable256 (X : Bloc) (H D : ℝ) : Prop :=
  ‖forward (rad 0) w.2.1.2.1 X‖ ≤ Real.exp (D*A)*H ∧
  (∀ l ≤ F.grid.k, Bound ν₀ 256 (((stageRoom).safe l).indicator (inputJet (stageRoom) (rad 0) X l))
    (Real.exp (D*A)*H)) ∧
  ∀ {k} (hk : k ≤ endIndex) (l : ℕ), l ≤ F.grid.k →
    Capped ν₀ 256 (fedValue board hk X l) (Real.exp (D*A)*H)

theorem shape_scalable256 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      (board.room.self_of_nhds).data.g ≤ 1 →
      ∀ {X : Bloc} {H : ℝ},
      ‖forward (Tangent.Radii.radius N A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      ShapeScalable256 board X H (historyExponent m+52) := by
  filter_upwards [shape_jet_high (by decide : 0 < (256:ℕ)) W φ ψ m B,
    shape_account W φ ψ m B,shape_coord_small (W:=W) (B:=B) φ ψ m, annularGain_large 128,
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
  exact fedValue_price256 board hk X hu (hc (r:=r₀) h hl _)
    (normalization_bound h₀ hx hv) l hℓ

end ShapeGauges
end Critical.Shield.Method.Vary
end
