import Critical.TangentSlotLongTwin
import Critical.TangentSlotLongZero
import Critical.TangentSlotPair
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotLongMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotLongMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotLongMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



theorem long_motion (hd : DecisionJets W φ m B) (h : Regime C N θ)
    (hk : k ≤ endIndex) (X : TangentV) (hw : w ∈ Plate β J A) (hi : i < s.grid.k)
    (hki : level s N θ k ≤ i) (nh : (k : ℝ) ≤ A)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {R : ℝ} (hR : A^8*(t₀) ≤ R) (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      z.1 ∈ (h₀).safe i → ∀ u : H₀, Inside u x (R/5) →
        (d.motion hk X).response i z.1 u = (d.motion hk X).response i z.2 u := by
  obtain ⟨hr,hp,hu⟩ := d.long_interior hw hi hB hφ hm ha hR
  have he := (h₀).twin_match hi x hr (show _ ≤ R by linarith only [hu,hp])
  have hg (a : Fin k) :
      R/5 + (cost₀) + A^2/lattice N A θ k a + A^2/2/lattice N A θ k a ≤ R := by
    have hh := a.isLt.trans_le hk
    have hb := (d.level_le hk a.isLt.le h).trans hki
    have he := (s.scheduled d.fit d.small hh.le).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hb))
    rw [Mesh.logPoint,min_eq_left hi] at he
    have hd' := (Real.log_le_log_iff (d.fit.pos hh.le)
      (Real.sqrt_pos.mpr (s.grid.pos _))).mp he
    rw [div_right_comm (A^2) 2,div_eq_mul_inv _ (lattice N A θ k a:ℝ),lattice,inv_order hh]
    have h₁ : 1 ≤ A := by linarith only [s.large]
    have h₂ : 4*A^2 ≤ A^8 :=
      (mul_le_mul_of_nonneg_right (by linarith only [s.large] : 4 ≤ A)
        (sq_nonneg _)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ h₁ (by decide))
    linarith only [hu,hp,hR,mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (s.grid.t (i+1))),
      mul_le_mul_of_nonneg_left hd' (sq_nonneg A),mul_nonneg (sq_nonneg A) (d.fit.pos hh.le).le]
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [he,(h₀).match_rate (π₀) hi.le (testing R x),
    d.same_directions hk X hi hw nh hφ hm hg x,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae ((h₀).frozen_zero_on (π₀) hi.le hn)]
    with z hz hv hm' hs
  intro h₁ u hf
  let V := (d.motion hk X).perturb
  obtain ⟨_,hsafe,hn'⟩ := hd (h₀) hi.le
  have hgood := (h₀).frozenSafe_good (show z.1 ∈ (h₀).frozenSafe i by rw [hsafe];exact h₁)
  have he' := hs hgood (V.average volume z.1 - V.average volume z.2) x (R/5) hm' u hf
  rw [hn',map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  exact he'.trans (hv hz _ u hf)

end Board
end Gauge
end Critical.Shield.Method.Vary

