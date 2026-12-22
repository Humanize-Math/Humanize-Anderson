import Critical.AnnulusBallSmall

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "touching" => fun x => Room.touch (h₀) l x \ E

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem initial_radius : s.startTime ≤ (r₀)^2 := by
  let p := s.scheduled d.fit d.small (Nat.zero_le _)
  have he : s.startTime ≤ (d.site (Nat.zero_le _)).S :=
    (s.grid.first _ p.bound).trans ((h₀).shot_before (d.level_open (Nat.zero_le _)) p.arc)
  exact he.trans_eq (d.radius_time (Nat.zero_le _))

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem scaled_size (hg : 1 ≤ A*w.2.1.2.1) (X : TangentV) :
    scaling w A (r₀) X * shortSize s (passing w A (r₀) X) ≤ A^2*‖X‖ := by
  let V := forward (r₀) w.2.1.2.1 X
  let Z := scaling w A (r₀) X
  have hc : 0 < Z := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hz : Z * shortSize s (-Z⁻¹ • V) = shortSize s V := by
    change Z * (‖(-Z⁻¹) • V.1‖ + s.startTime * ‖(-Z⁻¹) • V.2.1.1‖ +
      ‖(-Z⁻¹) • V.2.1.2.1‖ + ‖(-Z⁻¹) • V.2.1.2.2‖) = _
    simp only [_root_.norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    change _ = ‖V.1‖ + s.startTime*‖V.2.1.1‖+‖V.2.1.2.1‖+‖V.2.1.2.2‖
    field_simp
  refine hz.trans_le ?_
  have hA := s.pos
  have h₁ := d.initial_radius
  have ht := s.startTime_pos
  have hr := ht.trans_le h₁
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hg) hA.le
  have he : s.startTime*‖V.2.1.1‖ ≤ ‖X.2.1‖ := by
    change s.startTime*‖X.2.1/(r₀)^2‖ ≤ _
    rw [norm_div,Real.norm_of_nonneg hr.le,←mul_div_assoc,div_le_iff₀ hr,mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
  have hu : ‖V.2.1.2.1‖ ≤ A*‖X.2.2.1‖ := by
    change ‖X.2.2.1 / (2*w.2.1.2.1)‖ ≤ _
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2*w.2.1.2.1),div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hg (norm_nonneg X.2.2.1),norm_nonneg X.2.2.1]
  have ha : ‖X.2.1‖ ≤ ‖X‖ := (norm_fst_le X.2).trans (norm_snd_le _)
  have hb : ‖X.2.2‖ ≤ ‖X‖ := (norm_snd_le X.2).trans (norm_snd_le _)
  have hd : ‖V.1‖ ≤ ‖X‖ := (norm_neg X.1).trans_le (norm_fst_le _)
  have hm : ‖Trajectory.Body.kinetic V.2.1‖ ≤ ‖X‖ := (norm_snd_le X.2.2).trans hb
  have hq : 3+A ≤ A^2 := by nlinarith only [s.large]
  unfold shortSize
  linarith only [he,ha,hu,mul_le_mul_of_nonneg_left ((norm_fst_le X.2.2).trans hb) hA.le,
    hd,hm,mul_le_mul_of_nonneg_right hq (norm_nonneg X)]


include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem origin_ratio (hj : j < endIndex) (hl : l ∈ between s N θ j)
    (ht : t₀ ≤ A^o*s.grid.t 0) :
    (A^o)⁻¹ ≤ ((r₀) / rad j)^(1/4:ℝ) := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hA := s.pos
  have hs : ((rad j)^2) ≤ s.grid.t (l+1) := by
    have hu := (s.scheduled d.fit d.small hj.le).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
    have hl' : l+1 ≤ s.grid.k := d.between_lt hj hl
    rw [Mesh.logPoint,min_eq_left hl'] at hu
    exact (Real.le_sqrt (d.fit.pos hj.le).le (s.grid.pos _).le).mp
      ((Real.log_le_log_iff (d.fit.pos hj.le) (Real.sqrt_pos.mpr (s.grid.pos _))).mp hu)
  have he : rad j ≤ A^o * (r₀) := by
    apply le_of_sq_le_sq
    · rw [mul_pow]
      rw [s.grid.start] at ht
      exact hs.trans (ht.trans (mul_le_mul (le_self_pow₀ (one_le_pow₀ ha) (by decide))
        d.initial_radius s.startTime_pos.le (sq_nonneg _)))
    exact mul_nonneg (by positivity) (d.fit.pos (Nat.zero_le _)).le
  have hx : (A^o)⁻¹ ≤ (r₀) / rad j := by
    rw [le_div_iff₀ (d.fit.pos hj.le),inv_mul_le_iff₀ (by positivity)]
    exact he
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hx (by norm_num : (0:ℝ) ≤ 1/4))
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
    (by positivity : 0 < (A^o)⁻¹) (inv_le_one_of_one_le₀ (one_le_pow₀ ha))
      (show (1/4:ℝ) ≤ 1 by norm_num)

end Board
end Gauge
end Critical.Shield.Method.Vary

