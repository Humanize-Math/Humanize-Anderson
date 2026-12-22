import Critical.TangentThermalPreold
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalLadderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


theorem price_lag (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j ≤ endIndex)
    {r : ℕ} (hi : i ≤ j) (hi' : j ≤ i+r) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    d.charge (hi.trans hj) X ≤ A^r * d.request p z.size x X j := by
  intro z p
  have hn := d.fit.positive.le
  have ha := hn.trans d.fit.low
  have hh : ∀ a ≤ endIndex, ∀ b ≤ a, z.W b ≤ A^(a-b)*z.W a := by
    intro a ha'
    induction a with
    | zero =>
      intro b hb
      obtain rfl := Nat.eq_zero_of_le_zero hb
      simp
    | succ a ih =>
      intro b hb
      rcases eq_or_lt_of_le hb with rfl|hb'
      · simp
      have hw : z.step a ^ (1/4:ℝ) ≤ A := by
        refine (Real.rpow_le_self_of_one_le (z.step_large a ha') (by norm_num)).trans
          ((h.bounds d.fit ha').2.2.trans ?_)
        rw [←Real.rpow_mul_natCast (zero_le_one.trans hn)]
        exact (Real.rpow_le_self_of_one_le hn (by push_cast;linarith only [h.short])).trans d.fit.low
      refine (ih (Nat.le_of_succ_le ha') b (Nat.le_of_lt_succ hb')).trans ?_
      rw [show a+1-b=a-b+1 by omega,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((z.step_pow a ha').symm.le.trans
        (mul_le_mul_of_nonneg_right hw (z.positive _ ha').le)) (pow_nonneg s.pos.le _)
  have he := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) i (hi.trans hj)
  change (load₀).D i X ≤ _ at he
  rw [d.reading_charge i (hi.trans hj) X] at he
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have h₀' := zero_lt_one.trans_le h.ready.large
    positivity
  have hm : 0 ≤ Readings.size z.size x :=
    add_nonneg (mul_nonneg (abs_nonneg _) hz) (expense_nonneg _ _ _)
  have hu : p.W i ≤ A^r * p.W j := (hh j hj i hi).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega)) (z.positive j hj).le)
  refine he.trans ?_
  unfold request
  rw [←mul_assoc,mul_comm (A^r*p.W j)]
  have he' := Blocks.le_peak (p := p) (s := d.physicalReadings.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he'
  have hp := (d.reading_nonnegative X 0 (Nat.zero_le _)).1.trans he'
  exact mul_le_mul (le_add_of_nonneg_left hm) hu (p.weight _ (hi.trans hj)).le (add_nonneg hm hp)

theorem cross_small {γ : ℝ} (hγ : 0 < γ) (c D : ℝ) :
    ∀ᶠ A in atTop, ∀ {S : ℝ}, 0 < S → S⁻¹ ≤ Real.exp A^6 → crossFee A c D γ S ≤ 1 := by
  have htend := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) 1
    (by norm_num)).const_mul (216*D^2)
  rw [mul_zero] at htend
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop ((34+c)/γ),
    htend.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with A ha hk h S hs hu
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  simp only [neg_mul,one_mul] at h
  have hh : Real.exp A^33*Real.exp (-(γ*A^2))*Real.exp (c*A) ≤ Real.exp (-A) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hk) ha]
  have hv : (D*A/S^2)^2 ≤ (D*A)^2*(Real.exp A^6)^4 := by
    rw [div_pow,div_eq_mul_inv,←pow_mul,←inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hu 4) (sq_nonneg _)
  unfold crossFee
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 72*Real.exp A^9))
    (Real.exp_pos (-(γ*A^2))).le) (by positivity : 0 ≤ 3*Real.exp (c*A))).trans ?_
  have hw := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 216*D^2*A^2)
  exact (le_of_eq (by ring)).trans (hw.trans (by simpa only [mul_assoc] using h))

end Board
end Gauge
end Critical.Shield.Method.Vary
