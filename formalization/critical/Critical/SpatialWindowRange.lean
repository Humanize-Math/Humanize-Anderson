import Critical.SpatialWindowShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



local instance spatialWindowRangeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialWindowRangeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)



variable {r : ℕ}

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem upper_lag (hr : Regime C N θ) (hk : k ≤ endIndex) (hu : i ≤ k)
    (ht : k ≤ i+r) : rad k ≤ A^r * rad i := by
  have ha := s.pos
  have hm : (N^θ)^2 ≤ A := by
    refine le_trans ?_ d.fit.low
    rw [←Real.rpow_mul_natCast (zero_lt_one.trans d.fit.positive).le]
    exact (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
      (show θ*(2:ℕ) ≤ (1:ℝ) by push_cast;linarith only [hr.short])).trans_eq (Real.rpow_one _)
  have he (k : ℕ) (hu : i ≤ k) (hk : k ≤ endIndex) : rad k ≤ A^(k-i)*rad i := by
    induction k,hu using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have hh := (div_le_iff₀ (d.fit.pos (Nat.le_of_succ_le hk))).mp
        ((hr.bounds d.fit hk).2.2.trans hm)
      refine hh.trans ?_
      rw [show k+1-i=k-i+1 by omega,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) ha.le
  exact (he k hu hk).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [s.large] : 1 ≤ A) (by omega)) (d.fit.pos (hu.trans hk)).le)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem lag_radii (hk : k ≤ endIndex) (hr : Regime C N θ)
    (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A) (hl : l < level s N θ k)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (hD : r+3 ≤ D)
    (ht : k ≤ i+r) :
    d.GuardRadii hk i l D := by
  have ha : 2 ≤ A := by linarith only [s.large]
  have ha' : 1 ≤ A := by linarith
  have hp := s.pos
  have hl' : l+1 ≤ s.grid.k := hl.trans_le (s.scheduled d.fit d.small hk).bound
  have he : A^2/2 ≤ A^D/2/2 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ ha' (by omega)
  refine ⟨(d.template hk hn).1.trans he,?_,?_⟩
  · intro b hb a h₁
    exact (d.spread_channel hk hw hφ hm (hb.trans (Nat.le_of_lt hl')) (Fin.last b) a h₁).trans
      (div_le_div_of_nonneg_right he (by positivity))
  intro a hu
  have hv : Real.sqrt t₀ ≤ A^r * rad a := by
    have hc := (s.grid.logPoint_mono hl).trans (s.scheduled d.fit d.small hk).arc.1
    rw [Mesh.logPoint,min_eq_left hl'] at hc
    exact ((Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _))
      (d.fit.pos hk)).mp hc).trans (d.upper_lag hr hk a.isLt.le
        (ht.trans (Nat.add_le_add_right hu r)))
  have he : (A*A)*A^r ≤ A^D/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ A*A*A^r)).trans ?_
    rw [show A*A*A^r*A = A^(r+3) by rw [pow_add]; ring]
    exact pow_le_pow_right₀ ha' hD
  rw [div_eq_mul_inv _ (lattice N A θ k a:ℝ),lattice,inv_order (a.isLt.trans_le hk)]
  refine (mul_le_mul (mul_le_mul hdep (Nat.floor_le hp.le) (by positivity) hp.le)
    hv (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (d.fit.pos (a.isLt.le.trans hk)).le


end Board
end Gauge
end Critical.Shield.Method.Vary
