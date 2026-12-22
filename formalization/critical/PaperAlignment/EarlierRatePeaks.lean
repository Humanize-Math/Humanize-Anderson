import PaperAlignment.EarlierRateTerms
import Critical.TransitFrozenSensor

/-! Deterministic local suprema of the tested response itself, with no assumed input estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierRatePeaksInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))


def rateValues {s : Gauge W φ m B A} (x : UnitTorus) (R : ℝ) (j : ℕ) (Q : UnitTorusL2 → ℝ) : Set ℝ :=
  Insert.insert 0 {t | ∃ a : UnitTorus, dist a x ≤ R/5 + 2*Real.sqrt (s.grid.t (j+1)) ∧
    ∃ l, t = |Q ((m.probes (Real.sqrt (s.grid.t (j+1)))).p l a)|}

def ratePeak {s : Gauge W φ m B A} (x : UnitTorus) (R : ℝ) (j : ℕ) (Q : UnitTorusL2 → ℝ) : ℝ :=
  max 0 (sSup (rateValues (s:=s) x R j Q))

theorem ratePeak_above {Q : UnitTorusL2 → ℝ}
    (h : ∃ L, ∀ (a : UnitTorus) l, |Q ((m.probes (r₁)).p l a)| ≤ L)
    (a : UnitTorus) (ha : dist a x ≤ R/5 + 2*(r₁))
    (l : Fin (m.probes (r₁)).m) :
    |Q ((m.probes (r₁)).p l a)| ≤ ratePeak (s:=s) x R j Q := by
  obtain ⟨L,hL⟩ := h
  have hb : BddAbove (rateValues (s:=s) x R j Q) := by
    refine ⟨max 0 L,?_⟩
    rintro u (rfl|⟨a,_,l,rfl⟩)
    · exact le_max_left _ _
    exact (hL a l).trans (le_max_right _ _)
  exact (le_csSup hb (Set.mem_insert_of_mem _ ⟨a,ha,l,rfl⟩)).trans (le_max_right _ _)

theorem ratePeak_le {Q : UnitTorusL2 → ℝ} (hL : 0 ≤ L)
    (h : ∀ a : UnitTorus, dist a x ≤ R/5 + 2*(r₁) → ∀ l, |Q ((m.probes (r₁)).p l a)| ≤ L) :
    ratePeak (s:=s) x R j Q ≤ L := by
  refine max_le hL (csSup_le (Set.insert_nonempty _ _) ?_)
  rintro w (rfl|⟨a,ha,l,rfl⟩)
  · exact hL
  exact h a ha l

variable {F c ξ U₀ : ℝ}
variable {d} in
theorem earlier_rate_finite {M₀ : ℝ} {hj : j < s.grid.k}
    (hp : (h₀).Panel hj z M₀ C F) (hr : RateProbes s K)
    (v : Input) (T : Op) :
    ∃ L, ∀ a : UnitTorus, ∀ l,
      |(h₀).earlierRow hj z v T ((m.probes (r₁)).p l a)| ≤ L := by
  let V := ‖kinetic v.2.1‖*s.reserve + ‖T‖
  refine ⟨sensorCost q K*s.grid.t (j+1)*V + earlierFormFee s j v T*F,?_⟩
  intro a l
  have hv := (h₀).frozen_kinetic_sensor hj z (v:=v) (D:=T) (η:=V) hr
    (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)) a
  have hv' := (norm_le_pi_norm ((h₀).frozenVectorRate j z v T a) l).trans hv
  rw [Real.norm_eq_abs] at hv'
  have he := abs_le.mp (hp.earlier_signed a l v T)
  rw [abs_le] at hv' ⊢
  constructor <;> linarith only [hv',he]

end Board
end Gauge
end Critical.Shield.Method.Vary