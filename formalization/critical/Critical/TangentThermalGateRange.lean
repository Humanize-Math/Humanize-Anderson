import Critical.TangentThermalGateMask
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalGateRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {S : ℝ} {o k : ℕ}

def gateWidth (A : ℝ) (o : ℕ) := A^(o+2)+1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gate_range (ha : 1 ≤ A) (hs : 0 < S) (hl : s.grid.t l ≤ S)
    (hu : S ≤ A^o * s.grid.t (k+1)) :
    Room.saved (s:=s) l+Real.sqrt (s.grid.t (k+1)) ≤
      gateWidth A o*Real.sqrt (s.grid.t (k+1)) ∧
    Shot.priceAt s k ≤ q.setup.M*A^o / S := by
  have ht := s.grid.pos (k+1)
  have he : Real.sqrt (s.grid.t l) ≤ A^o * Real.sqrt (s.grid.t (k+1)) := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact (hl.trans hu).trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_pow₀ ha) (by norm_num)) ht.le)
  constructor
  · rw [Room.saved,gateWidth,add_mul,one_mul,pow_add,mul_comm (A^o),mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) _
  · rw [Shot.priceAt,div_le_div_iff₀ ht hs,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu q.setup.nonneg

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem site_earlier (hi : i ≤ endIndex) (hk : indices i ≤ k)
    (hk' : k < s.grid.k) : (d.site hi).S ≤ s.grid.t (k+1) := by
  have hw : rtime i ≤ s.grid.logPoint (k+1) :=
    (s.scheduled d.fit d.small hi).arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hk))
  have hh : RealAxis.HeatSymbol.time (-(rtime i)) ≤
      RealAxis.HeatSymbol.time (-(s.grid.logPoint (k+1))) := by
    rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) 2
  rw [s.grid.logPoint_time,min_eq_left hk'] at hh
  exact hh

def GateRates (X : TangentV) (hi : i ≤ endIndex) (E : Set Z₀) (l : ℕ) (x : UnitTorus)
    (o : ℕ) (L : ℝ) : Prop :=
  ∀ k ∈ Finset.Ico (indices i) l, d.GateVector X hi E k x (gateWidth A o) L

theorem past_rates (X : TangentV) (hi : i ≤ endIndex) {E : Set (ℕ → Ω)}
    {x : UnitTorus} (h : d.GateRates X hi E l x o L)
    (ha : 1 ≤ A) (hs : 0 < S) (ht : s.grid.t l ≤ S)
    (hl : l ≤ s.grid.k) (hu : S ≤ A^o*(d.site hi).S) (hL : 0 ≤ L) :
    ∃ Y : Z₀ → ℝ, (∀ z, 0 ≤ Y z) ∧
      Bound ((ν₀).restrict E) 16 Y ((q.setup.loss.K*A)*(sensorBudget m (gateWidth A o)*L)) ∧
      ∀ z, ∀ f : UnitTorusDomain, Screen.Supported f (testing (Room.saved (s:=s) l) x) →
        ‖(∑ k ∈ Finset.Ico (indices i) l, s.update k (d.pastRate hi X k z)) (f:H₀)‖ ≤
          q.setup.M*A^o/S*Y z*‖(f:H₀)‖ := by
  let T := Finset.Ico (indices i) l
  have hQ (k) (hk : k ∈ T) := gate_range (s:=s) (k:=k) ha hs ht
    (hu.trans (mul_le_mul_of_nonneg_left
      (d.site_earlier hi (Finset.mem_Ico.mp hk).1 ((Finset.mem_Ico.mp hk).2.trans_le hl))
      (pow_nonneg (by positivity) o)))
  have he (k) (hk : k ∈ T) := (h k hk).apply ((Finset.mem_Ico.mp hk).2.trans_le hl)
    (by unfold gateWidth; positivity) (hQ k hk).1
  choose! Y hY hb hy using he
  refine ⟨fun z => ∑ k ∈ T, Y k z,fun z => Finset.sum_nonneg fun k hk => hY k hk z,?_,?_⟩
  · have hh : T.card ≤ s.grid.k := by unfold T; rw [Nat.card_Ico]; omega
    exact (Bound.uniform_sum (T:=Y) (by decide : (16:ℕ) ≠ 0) T hb).mono
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans s.grid.count)
        (mul_nonneg (sensorBudget_nonneg _ _) hL))
  intro z f hf
  dsimp only
  rw [ContinuousLinearMap.sum_apply,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (hy k hk z f hf).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hQ k hk).2
    (hY k hk z)) (norm_nonneg _)

end Board
end Gauge
end Critical.Shield.Method.Vary
