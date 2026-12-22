import Critical.SpatialRestartMacroClear
import Critical.TangentDuoRow
import Critical.TangentSlotNearAmount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSealFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroSealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_room (hi : i < s.grid.k) (ha : m.dependency ≤ A)
    (hR : 0 < R) (hy : y ∈ s.grid.arc i) (hM : 20000000*(sizeᵧ) ≤ R) :
    0 < R/5 + (cost₀) ∧ 10*(cost₀) ≤ R := by
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  refine ⟨by positivity,?_⟩
  have hb : (cost₀) ≤ A^2*(t₀) := by
    have := s.pos
    cases i with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ i =>
      refine (m.cost_bound s.grid (zero_lt_one.trans_le hn) i (Nat.lt_of_succ_lt hi)).trans ?_
      exact mul_le_mul ((mul_le_mul ha (Nat.floor_le s.pos.le) (Nat.cast_nonneg _) s.pos.le).trans_eq
        (sq A).symm) (Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ _) hi))
        (Real.sqrt_nonneg _) (sq_nonneg _)
  have hw : A^2 ≤ A^3 := pow_le_pow_right₀ (by linarith only [s.large]) (by decide)
  have he := (terminal_after hi hy).2
  have hc' := mul_le_mul hw he (Real.sqrt_nonneg _) (pow_nonneg s.pos.le _)
  have ha := s.pos
  linarith only [hb,hM,hc',show 0 ≤ A^3*Real.exp y by positivity]


theorem terminal_seal (hd : DecisionJets W φ m B)
    (r : s.Shot y) (hi : (head₁) ≤ l) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hw : A ≤ -w.1) (hk : (level) k ≤ l) (hθ : 0 < θ)
    (hφ : 2*φ.radius ≤ (r₁)) (hm : m.d.φ.radius ≤ (r₁)) (ha : m.dependency ≤ A)
    (hR : 80*(r₁)*Real.exp t ≤ R) (hM : 20000000*(sizeᵧ) ≤ R) (x : UnitTorus) (X : Column) (v : Input) (a : ℝ) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) →
        s.potentialAt (head₁) w z.1 u = s.potentialAt (head₁) w z.2 u) ∧
      (z.1 ∈ h.safe l → z.2 ∈ h.safe l →
        ∀ u : H₀, Inside u x (R/5) →
          b.earlierJet k X v a (head₁) z.1 u = b.earlierJet k X v a (head₁) z.2 u) := by
  obtain ⟨_,hr,hp,hn⟩ := b.terminal_local_cell hw hl ht hk hθ hφ hm hR
  obtain ⟨ht',hc⟩ := terminal_room (hi.trans_lt hl) ha hr r.arc hM
  have htw := b.terminal_steps hd k X (hi.trans_lt hl) hw (b.terminal_span hθ)
    (by linarith only [hφ]) (by linarith only [hm]) x v ht'
    (show _ ≤ R by linarith only [hp _ hi,hc,hr]) hn
  have hsafe : h.safe l ⊆ h.safe (head₁) := Shot.later_safe h hi
  filter_upwards [htw] with z hz
  refine ⟨hz.1,fun hz₁ hz₂ u hu => ?_⟩
  obtain ⟨hp',hq'⟩ := hz.2 (hsafe hz₁) (hsafe hz₂) u hu
  simp only [earlierJet,correctedJet,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,hq',hp']


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
