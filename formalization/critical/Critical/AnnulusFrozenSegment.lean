import Critical.AnnulusFrozenRetained
import Critical.AnnulusEvenLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSegmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




private theorem nearby_weight (p : Tangent.Budget) (ha : 1 ≤ A)
    (hg : 1 ≤ p.a) (hc : p.A ≤ A) (hj : j ≤ p.J) (hk : k ≤ j) :
    p.W k ≤ A^(j-k)*p.W j := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hk with rfl|hk
    · simp
    have hu := p.weight j (Nat.le_of_succ_le hj)
    have hv := p.weight _ hj
    have he := (le_mul_of_one_le_left hu.le hg).trans ((p.force j hj).trans
      (mul_le_mul_of_nonneg_right hc hv.le))
    refine (ih (Nat.le_of_succ_le hj) (Nat.le_of_lt_succ hk)).trans ?_
    rw [show j+1-k=j-k+1 by omega,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (pow_nonneg (zero_le_one.trans ha) _)

theorem nearby_charge (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j ≤ endIndex)
    {r : ℕ} (hi : j-r ≤ k) (hk : k ≤ j) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    (load₀).D k X ≤ A^r * d.request p z.size x X j := by
  intro z p
  have ha := d.fit.positive.le.trans d.fit.low
  have hu : p.A ≤ A := by
    refine le_trans (b:=N) ?_ d.fit.low
    exact (le_self_pow₀ p.large (by decide : 10 ≠ (0:ℕ))).trans
      (z.small.trans (Real.rpow_le_self_of_one_le d.fit.positive.le (by norm_num)))
  have ht := nearby_weight p ha z.factor hu hj hk
  have hw : p.W k ≤ A^r * p.W j :=
    ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (p.weight _ hj).le)
  have he := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he
  have hp := (d.reading_nonnegative X 0 (Nat.zero_le _)).1.trans he
  have hl := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) k (hk.trans hj)
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  refine hl.trans ?_
  unfold request
  rw [←mul_assoc,mul_comm (A^r*p.W j)]
  exact mul_le_mul (le_add_of_nonneg_left hm) hw (p.weight _ (hk.trans hj)).le (add_nonneg hm hp)


theorem segment_price {D : ℝ} {r : ℕ} (hm : |M| ≤ A)
    (ha : 4 ≤ A) (hn : 1 ≤ N) (hs : N ≤ A)
    (hh : 0 ≤ H) (hd : D ≤ A^r * H) :
    (2*(|M*Real.log N|+1))^4 * (2*D + Real.exp (-A)*H) ≤ A^(r+13)*H := by
  have ha₁ : 1 ≤ A := by linarith only [ha]
  have hl : |M*Real.log N| ≤ A^2 := by
    rw [abs_mul,abs_of_nonneg (Real.log_nonneg hn),sq]
    exact mul_le_mul hm ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn)).trans
      (by linarith only [hs])) (Real.log_nonneg hn) (by linarith only [ha])
  have hg : 2*(|M*Real.log N|+1) ≤ A^3 := by
    rw [pow_succ]
    have he := mul_le_mul_of_nonneg_left ha (sq_nonneg A)
    linarith only [he,hl,one_le_pow₀ (n:=2) ha₁]
  have hu : Real.exp (-A)*H ≤ A^r * H :=
    mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.mpr (by linarith only [ha])).trans
      (one_le_pow₀ ha₁)) hh
  have he : 2*D + Real.exp (-A)*H ≤ A*(A^r*H) := by
    linarith only [hd,hu,mul_nonneg (pow_nonneg (zero_le_one.trans ha₁) r) hh,
      mul_le_mul_of_nonneg_right ha
      (mul_nonneg (pow_nonneg (zero_le_one.trans ha₁) r) hh)]
  exact ((mul_le_mul_of_nonneg_left he (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 4) (by positivity))).trans_eq
      (by rw [pow_add];ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
