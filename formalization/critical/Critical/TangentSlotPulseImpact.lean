import Critical.TangentSlotPulseEstimate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseImpactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseImpactSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseImpactBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_update (k o : ℕ) {S : ℝ} (ha : 1 ≤ A) (hs : 0 < S)
    (hu : S ≤ A^o * s.grid.t (k+1)) (Q : C(UnitTorus,ℝ)) {H : ℝ} (hh : 0 ≤ H)
    (x : UnitTorus) (hQ : ∀ a, dist a x ≤ gateWidth A o*Real.sqrt (s.grid.t (k+1)) → |Q a| ≤ H)
    (u : UnitTorusDomain) (hu' : Screen.Supported u (testing (A^2*Real.sqrt S) x)) :
    ‖s.update k Q (u:H₀)‖ ≤ q.setup.M*A^o / S * H * ‖(u:H₀)‖ := by
  have ht := s.grid.pos (k+1)
  have he : Real.sqrt S ≤ A^o * Real.sqrt (s.grid.t (k+1)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact hu.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_pow₀ ha) (by norm_num)) ht.le)
  have hv : A^2*Real.sqrt S + Real.sqrt (s.grid.t (k+1)) ≤
      gateWidth A o*Real.sqrt (s.grid.t (k+1)) := by
    rw [gateWidth,add_mul,one_mul,pow_add,mul_comm (A^o),mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left he (sq_nonneg _)) _
  have hx : Shot.priceAt s k ≤ q.setup.M*A^o / S := by
    rw [Shot.priceAt,div_le_div_iff₀ ht hs,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu q.setup.nonneg
  exact (applied_update k Q hh u hu' (fun a h => hQ a (h.trans hv))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hh) (norm_nonneg _))

theorem pulse_sum (hi : i ≤ endIndex) (X : TangentV) (z : Z₀)
    (hl : l ≤ s.grid.k) (ha : 1 ≤ A) {S : ℝ} (hs : 0 < S)
    (hu : S ≤ A^o*(d.site hi).S) (x : UnitTorus) (Y : ℕ → ℝ)
    (hY : ∀ k ∈ Finset.Ico (indices i) l, 0 ≤ Y k)
    (hQ : ∀ k ∈ Finset.Ico (indices i) l, ∀ a,
      dist a x ≤ gateWidth A o*Real.sqrt (s.grid.t (k+1)) → |d.pastRate hi X k z a| ≤ Y k)
    (u : UnitTorusDomain) (hu' : Screen.Supported u (testing (A^2*Real.sqrt S) x)) :
    ‖(∑ k ∈ Finset.Ico (indices i) l, s.update k (d.pastRate hi X k z)) (u:H₀)‖ ≤
      (q.setup.M*A^o*(∑ k ∈ Finset.Ico (indices i) l, Y k))/S*‖(u:H₀)‖ := by
  rw [ContinuousLinearMap.sum_apply,mul_div_right_comm,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hx := hu.trans (mul_le_mul_of_nonneg_left
    (d.site_earlier hi (Finset.mem_Ico.mp hk).1 ((Finset.mem_Ico.mp hk).2.trans_le hl))
    (pow_nonneg s.pos.le o))
  exact pulse_update k o ha hs hx _ (hY k hk) x (hQ k hk) u hu'

end Board
end Gauge
end Critical.Shield.Method.Vary
