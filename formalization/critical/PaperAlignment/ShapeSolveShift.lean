import PaperAlignment.ShapeSolveWalk
import Critical.AnnulusEvenRequest

/-! Upper bounds for the actual shifted shape trials in every block. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveShiftOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem test_cost {a b T : ℝ} {Y : MatrixData} (p : Tangent.Budget)
    (ht : 2 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T) (hg : |p.g| ≤ T)
    (hY : ‖Y‖ ≤ T) (x : Bloc) : ‖Match.ShapeSolve.test p a b Y x‖ ≤ T^2*‖x‖ := by
  let v := Tangent.Match.trial a b p.g x
  have hh : ‖v‖ ≤ T^2*‖x‖ := Board.matched_trial ht ha hb hg x
  have hm := (norm_fst_le v.2).trans ((norm_snd_le v).trans hh)
  have hn := (norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans ((norm_snd_le v).trans hh))
  have hk : ‖x.1 • Y‖ ≤ T*‖x‖ := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul hY (norm_fst_le x) (norm_nonneg _) (by linarith only [ht])
  have ht' : 1 ≤ T := by linarith only [ht]
  have hu := (norm_snd_le x.2.2).trans ((norm_snd_le x.2).trans
    ((norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg x) ht')))
  change ‖(v.1,v.2.1,v.2.2.1,x.1 • Y + x.2.2.2)‖ ≤ _
  simp only [Prod.norm_def]
  refine max_le ((norm_fst_le v).trans hh) (max_le hm (max_le hn ?_))
  refine (norm_add_le _ _).trans ((add_le_add hk hu).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [ht]) (norm_nonneg x)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sensor_request (d : Sensor ν₀ N A τ) (p : Tangent.Budget)
    {Z T : ℝ} (x X : Bloc) (ht : 1 ≤ T) (hz : (T^2)⁻¹ ≤ Z)
    (hw : (T^3)⁻¹ ≤ p.W j) :
    ‖x‖ ≤ T^5*(p.W j*(Readings.size Z x + peak p (d.rows.series X))) := by
  have hh := Blocks.le_peak (p := p) (s := d.rows.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at hh
  have hp := (d.nonnegative X 0 (Nat.zero_le _)).1.trans hh
  have ht' := zero_lt_one.trans_le ht
  rw [←inv_mul_le_iff₀ (show 0 < T^5 by positivity)]
  refine le_trans ?_ (mul_le_mul hw
    ((Board.match_size ht hz x).trans (le_add_of_nonneg_right hp))
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (norm_nonneg _))
    ((by positivity : 0 ≤ (T^3)⁻¹).trans hw))
  exact le_of_eq (by ring)

theorem shape_request (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ} {Y : MatrixData}
    (ha : |a| ≤ Real.exp A) (hb : |b| ≤ Real.exp A) (hY : ‖Y‖ ≤ Real.exp A)
    (d : Sensor ν₀ N A τ) (x : Bloc) (hj : j ≤ (endIndex)) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    let X := Match.ShapeSolve.test p a b Y x
    ‖forward (rad 0) p.g X‖ ≤ Real.exp (13*A)*(p.W j*(Readings.size z.size x + peak p (d.rows.series X))) := by
  intro z p X
  let T := Real.exp A
  have ha' := h.ready.large.trans board.fit.low
  have ht : 2 ≤ T := by unfold T;linarith only [ha',Real.add_one_le_exp A]
  have ht' : 1 ≤ T := by linarith only [ht]
  have hr : (T^3)⁻¹ ≤ (rad 0) := by
    unfold T
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    push_cast
    exact (Real.exp_le_exp.mpr (by linarith only [board.fit.low])).trans board.fit.origin.1
  have h₁ : T⁻¹ ≤ w.2.1.2.1 := by
    unfold T
    rw [←Real.exp_neg]
    exact (stageRoom).annular_coupling ha'
  have hu : (T^2)⁻¹ ≤ z.size := by
    have h₃ : N⁻¹ ≤ N^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le h.ready.large (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : T⁻¹ ≤ N⁻¹ := inv_anti₀ (zero_lt_one.trans_le h.ready.large)
      (board.fit.low.trans (by unfold T;linarith only [Real.add_one_le_exp A]))
    rw [←inv_pow,sq]
    exact mul_le_mul h₁ (h₄.trans h₃) (by unfold T;positivity) hg.le
  have hw : (T^3)⁻¹ ≤ p.W j := Board.weight_lower ht' hr (board.fit.pos hj)
    ((Real.log_nonpos_iff (board.fit.pos hj).le).mp ((board.radius_upper hj).trans
      (by linarith only [ha'])))
  have h₄ : |p.g| ≤ 1 := (abs_of_pos hg).le.trans ((h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos h.ready.large (by norm_num)))
  have hn := sensor_request d p x X ht' hu hw
  refine (Board.matched_forward ht hr h₁ X).trans ((mul_le_mul_of_nonneg_left
    ((test_cost p ht ha hb (h₄.trans ht') hY x).trans
      (mul_le_mul_of_nonneg_left hn (sq_nonneg _))) (by positivity)).trans_eq ?_)
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add]
  unfold T
  rw [←Real.exp_nat_mul]
  norm_num


end ShapeGauges
end Critical.Shield.Method.Vary
