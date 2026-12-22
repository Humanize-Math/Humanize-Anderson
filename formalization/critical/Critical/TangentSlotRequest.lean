import Critical.TangentSlotScaling
import Critical.TangentSlotGuard
import Critical.TangentThermalSlotPrices
import Critical.AnnulusEvenEnvelope
import Critical.SpatialWindowPrevious
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotRequestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotRequestSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotRequestBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
private theorem slot_weight (p : Tangent.Budget) (ha : 1 ≤ A)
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

theorem slot_request (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j ≤ endIndex)
    {r : ℕ} (hi : j-r ≤ k) (hk : k ≤ j) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    d.request p z.size x X k ≤ A^r * d.request p z.size x X j := by
  intro z p
  have ha := d.fit.positive.le.trans d.fit.low
  have hu : p.A ≤ A := by
    refine le_trans (b:=N) ?_ d.fit.low
    exact (le_self_pow₀ p.large (by decide : 10 ≠ (0:ℕ))).trans
      (z.small.trans (Real.rpow_le_self_of_one_le d.fit.positive.le (by norm_num)))
  have ht := slot_weight p ha z.factor hu hj hk
  have hw : p.W k ≤ A^r * p.W j :=
    ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (p.weight _ hj).le)
  have he := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he
  have hp := (d.reading_nonnegative X 0 (Nat.zero_le _)).1.trans he
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)

  unfold request
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (add_nonneg hm hp)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_interval (s : Gauge W φ m B A)
    (hi : level s N θ i ≤ k) (hj : k < level s N θ (j+1)) (h : i ≤ j) :
    ∃ a : ℕ, i ≤ a ∧ a ≤ j ∧ k ∈ between s N θ a := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact ⟨0,le_rfl,le_rfl,Finset.mem_Ico.mpr ⟨hi,hj⟩⟩
  | succ j ih =>
    by_cases h₁ : k < level s N θ (j+1)
    · have h₂ : i ≤ j := by
        rcases Nat.eq_or_lt_of_le h with h | h
        · subst i; exact False.elim (not_lt.mpr hi h₁)
        · exact Nat.le_of_lt_succ h
      obtain ⟨a,ha,hb,hc⟩ := ih h₁ h₂
      exact ⟨a,ha,hb.trans (Nat.le_succ _),hc⟩
    exact ⟨j+1,h,le_rfl,Finset.mem_Ico.mpr ⟨le_of_not_gt h₁,hj⟩⟩

theorem slot_discount (p : ℕ) :
    ∀ᶠ A : ℝ in atTop, Real.exp (A/32000)*A^p + 1 ≤ Real.exp (A/8000) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) (3/32000)
    (by norm_num)).const_mul 2
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),
    he.eventually (ge_mem_nhds zero_lt_one)] with A ha he
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at he
  have h₁ := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (by linarith only [ha] : 0 ≤ A/32000)) (one_le_pow₀ (n:=p) ha)
  have h₂ := mul_le_mul_of_nonneg_left he (Real.exp_pos (A/32000)).le
  rw [← Real.exp_add,show A/32000+3/32000*A = A/8000 by ring] at h₂
  linarith only [h₁,h₂]

end Board
end Gauge
end Critical.Shield.Method.Vary

