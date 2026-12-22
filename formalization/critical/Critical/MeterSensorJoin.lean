import Critical.MeterSensorOutside
import Critical.MeterSensorSilent
import Critical.MeterSensorAwake
import Critical.MeterSensorAllowance
import Critical.MeterSensorInner

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterQuietJoinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


open Even.Pieces Room
def EighthTests (X : TangentV) {j : ℕ} (hj : j < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, Capped ν₀ 8 (d.testedMark X (lagged hj) h₁ hx p)
        (Cubic.Warm.reach N*H/(radiusTime b)^3/4)

def awakeDepth (θ : ℝ) := 4*(pdepth θ 32+2)+5

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem awake_rest_event (h : Regime C N θ) {j : ℕ} (hj : j < endIndex)
    (hp : d.Pulses) {l : ℕ} (hl : l ∈ Set.Icc (indices j) (indices (j+1)))
    (hi : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (hx : t ≤ rtime (j+1))
    (hA : Room.startFactor B ≤ A) (ha : 4 ≤ A)
    (hcost : ∀ {i : ℝ}, 0 ≤ i → i ≤ q.setup.loss.K*A →
      i*((2*(A^(awakeDepth θ+1+3)+2)+1)^4*Real.exp (-(1/50)*A)) ≤ Real.exp (-(1/100)*A))
    (x : UnitTorus) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ Real.exp (-(1/100)*A) ∧
      ∀ z ∉ S, Rest (h₀) (nearFace s N θ j) l x (A^3*Real.exp t) z := by
  obtain ⟨_,hy⟩ := d.nearFace_range h hj hl.1 hi ht hx hA
  have hh : (Real.exp t)^2 ≤ 4*s.grid.t l := by
    have hu := (s.grid.onArc hi.le ht).after
    change RealAxis.HeatSymbol.time (-t) ≤ _ at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) (s.grid.pos _).le)
  have he : Real.exp t ≤ A^(awakeDepth θ+1)*Real.sqrt (s.grid.t (nearFace s N θ j)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le,←pow_mul]
    refine hh.trans ((mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (s.grid.pos _).le
    refine (mul_le_mul_of_nonneg_right ha (pow_nonneg s.pos.le _)).trans ?_
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by unfold awakeDepth;omega)
  have he' : (h₀).Activation l (Real.exp (-(1/50)*A)) :=
    fun k hk => hp hj k (hk.trans_le hl.2)
  obtain ⟨S,hS,hb,hc⟩ := (h₀).awake_ball hi.le he' (Real.exp_pos _).le _ he x
  exact ⟨S,hS,hb.trans (hcost (Nat.cast_nonneg _) ((Nat.cast_le.mpr hi.le).trans s.grid.count)),hc⟩

variable {d} {c F D₁ : ℝ}

theorem SilentTests.inner (hr : Regime C N θ) {hj : j < endIndex}
    (h : d.SilentTests X hj w.2.1.2.1 H c F D₁)
    (hp : d.Pulses) (hv : d.Travelled) (hw : w ∈ Plate β J A) (hu : β ≤ 1/100000000)
    (hA : Room.startFactor B ≤ A) (ha : 4 ≤ A)
    (hc : 0 < c) (he : c*D₁ ≤ 1/3200) (hf : 0 ≤ F) (hh : 0 ≤ H)
    (hcost : ∀ {i : ℝ}, 0 ≤ i → i ≤ q.setup.loss.K*A →
      i*((2*(A^(awakeDepth θ+1+3)+2)+1)^4*Real.exp (-(1/50)*A)) ≤ Real.exp (-(1/100)*A))
    (h₂ : 2*Real.exp (-(1/100)*A) ≤ Real.exp (-(1/200)*A))
    (h₆ : 16*A^6*Real.exp (-(1/3200)*A) ≤ 1)
    (h₈ : d.EighthTests X hj H) : d.InnerTests X hj w.2.1.2.1 H c F D₁ := by
  intro l hl t hx ht h₁ p hnear
  have hb : t ≤ -A/100 := ht.2.trans (by linarith only [d.radius_upper hj])
  have hi := before_finish s h₁ hx hb hu
  obtain ⟨E,hE,hm,hq⟩ := d.awake_rest_event hr hj hp hl hi hx ht.2 hA ha hcost p.1
  have hq' : (h₀).safe l ∩ Eᶜ ⊆ (h₀).safe l ∩
      {z | Rest (h₀) (nearFace s N θ j) l p.1 (A^3*Real.exp t) z} :=
    fun z hz => ⟨hz.1,hq z hz.2⟩
  have hm' := (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans h₂
  have h₇ := (h₈ l hl t hx ht p).bound (hv.tested_measurable X (lagged hj) h₁ hx p)
  obtain ⟨_,_,hg,_⟩ := Room.unmarked_strength hw (d.fit.positive.le.trans d.fit.low)
  have hk := h l hl t hx ht p hnear
  have hy (R : ℝ) (hR : R < D₁*A*Real.exp t) :=
    awake_price d.fit.positive.le d.fit.low hg hh (Alarm.Mass.pos t) hc he hf
      (show R ≤ D₁*A*Real.sqrt (radiusTime t) by rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le];exact hR.le) h₆
  have hs := (h₀).safe_meas h₁
  constructor
  · intro R hR hL hD
    have h₃ := Twin.awake (A:=A) h₇ hs hE hq'
      (le_trans (le_mul_of_one_le_left measureReal_nonneg (by norm_num : (1:ℝ) ≤ 2)) hm')
      (hk.long R hR hL hD) (by linarith only [hy R hL,mul_nonneg h₇.pos (Real.exp_pos (-(1/1600)*A)).le])
    refine (h₃.major ?_).mono (by linarith only [])
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [d.tested_live,Set.indicator_of_mem hz]
  · intro R hR hL
    have h₃ := Twin.awake_pair (hm:=(OffBall.rawInfo W (Metric.closedBall p.1 R)).le)
      (A:=A) h₇ hs hE hq' hm' (hk.diagonal R hR hL) (hy R hL)
    refine (h₃.major ?_).mono (by linarith only [])
    filter_upwards [ae_restrict_mem (hs.prod hs)] with z hz
    rw [d.tested_live,Set.indicator_of_mem hz.1,Set.indicator_of_mem hz.2]

end Board
end Gauge
end Critical.Shield.Method.Vary
