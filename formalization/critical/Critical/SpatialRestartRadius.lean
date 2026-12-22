import Critical.SpatialRestartEntry
import Critical.SpatialWindowRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartRadiusFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartRadiusSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartRadiusBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "rslot" => level s N θ k
variable {r : ℕ}

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_radius (hk : k ≤ endIndex) :
    Real.sqrt (s.grid.t (rslot)) ≤ rad k := by
  let p := s.scheduled d.fit d.small hk
  have hp : (rslot) ≤ s.grid.k := p.bound
  have he : s.grid.logPoint (rslot) ≤ Real.log (rad k) := p.arc.1
  rw [Mesh.logPoint,min_eq_left hp] at he
  exact (Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) (d.fit.pos hk)).mp he

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_cost (hk : k ≤ endIndex) (hd : m.dependency ≤ A) (hn : 1 ≤ (⌊A⌋₊:ℝ)) :
    m.cost s.grid (⌊A⌋₊:ℝ) (rslot) ≤ A^3 * rad k := by
  have hp := d.fit.pos hk
  have ha := s.pos
  have hb : (rslot) ≤ s.grid.k := (s.scheduled d.fit d.small hk).bound
  have ht := d.slot_radius hk
  cases h : (rslot) with
  | zero =>
    simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
    positivity
  | succ l =>
    rw [h] at hb ht
    have hc := m.cost_bound s.grid (zero_lt_one.trans_le hn) l hb
    refine hc.trans ((mul_le_mul
      (mul_le_mul hd (Nat.floor_le ha.le) (by positivity) ha.le) ht
      (by positivity) (by positivity)).trans ?_)
    rw [←sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [s.large] : 1 ≤ A) (by decide)) hp.le

structure WideGuard (hk : k ≤ endIndex) (i D : ℕ) : Prop where
  grid : Tangent.Radii.window N M + 2*(annulus N θ:ℝ)+1 ≤ A^D/2/2
  width : ∀ b ≤ (rslot), ∀ a : Fin k, b ≤ level s N θ a →
    let c := (h₀).channels b (Fin.last b)
    c.ε*c.φ.radius ≤ A^D/2/2/lattice N A θ k a
  span : ∀ a : Fin k, i ≤ (a:ℕ) →
    2*A^3 * rad k ≤ A^D/2/lattice N A θ k a


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem wide_guard (hk : k ≤ endIndex) (hr : Regime C N θ)
    (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hD : r+4 ≤ D) (ht : k ≤ i+r) :
    d.WideGuard hk i D := by
  have ha : 4 ≤ A := by linarith only [s.large]
  have ha' : 1 ≤ A := by linarith
  have hp := s.pos
  have hl' : (rslot) ≤ s.grid.k := (s.scheduled d.fit d.small hk).bound
  have he : A^2/2 ≤ A^D/2/2 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left (show 2 ≤ A by linarith) (sq_nonneg _)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ ha' (by omega)
  refine ⟨(d.template hk hn).1.trans he,?_,?_⟩
  · intro b hb a h₁
    exact (d.spread_channel hk hw hφ hm (hb.trans hl') (Fin.last b) a h₁).trans
      (div_le_div_of_nonneg_right he (by positivity))
  intro a hu
  have hv := d.upper_lag hr hk a.isLt.le (ht.trans (Nat.add_le_add_right hu r))
  have he : 2*A^3*A^r ≤ A^D/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    refine le_trans (b:=4*(A^3*A^r)) (le_of_eq (by ring)) ?_
    refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ A^3*A^r)).trans ?_
    rw [show A*(A^3*A^r) = A^(r+4) by rw [pow_add]; ring]
    exact pow_le_pow_right₀ ha' hD
  rw [div_eq_mul_inv _ (lattice N A θ k a:ℝ),lattice,inv_order (a.isLt.trans_le hk)]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*A^3)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (d.fit.pos (a.isLt.le.trans hk)).le

end Board
end Gauge
end Critical.Shield.Method.Vary
