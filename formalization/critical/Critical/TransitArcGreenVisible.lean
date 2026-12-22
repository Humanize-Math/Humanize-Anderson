import Critical.TransitArcGreenDelta
import Critical.TransitArcGreenPulseFee
import Critical.SpatialRestartGreenTrial
import Critical.TangentSlotPulseRadii
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenVisibleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenVisibleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenVisibleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4



open Shot
local notation "ind" => level s N θ


variable {e r : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem point_rough (a : Contact (ℕ → Ω) β) (V : (ℕ → Ω) → Op) (z : ℕ → Ω) (p : PT)
    (hp : ∀ x, WarmLeg a z x A L γ) :
    ‖pulseChange a 0 V p z‖ ≤ (L/a.S)^2*‖V z‖ := by
  simp only [pulseChange,Pi.zero_apply,sub_zero]
  have hL : 0 ≤ L/a.S := (norm_nonneg _).trans (hp p.1).1
  refine (norm_inner_le_norm _ _).trans ?_
  rw [sq,mul_assoc,mul_comm (L/a.S) ‖V z‖]
  exact mul_le_mul (hp p.1).1 (((V z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hp p.2).1 (norm_nonneg _))) (norm_nonneg _) hL

def PulsePrice (m : Method q.setup) (A L γ : ℝ) : Prop :=
  ∀ {U : ℝ}, 0 ≤ U → U ≤ Real.exp ((historyExponent m+16)*A) →
    3*L^2*Real.exp (-(γ*A^2))*U ≤ Real.exp (-42*A) ∧
    L^2*U ≤ Real.exp ((historyExponent m+21)*A)

theorem point_pulse_price (m : Method q.setup) (L : ℝ) (hγ : 0 < γ) :
    ∀ᶠ A in atTop, PulsePrice m A L γ := by
  filter_upwards [pulse_point_price L (historyExponent m+16) hγ] with A ha
  intro U hu h
  simpa only [show historyExponent m+16+5 = historyExponent m+21 by ring] using ha hu h

theorem point_visible (hj : j ≤ endIndex) (hk : k ≤ endIndex) (hi : i ≤ k)
    (X : TangentV) (p : PT)
    (hg : d.ThermalRadii hk i (ind j) D (pulseRadius s (ind j) (d.site hj).S))
    (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg (d.site hj) z x A L γ)
    (hd : PulsePrice m A L γ) (hm : d.Channels) (ha : d.NoiseAgrees j) (he : e+1 ≤ D)
    (hE : ∀ᵐ z ∂ν₀, z ∉ E → (h₀).frozenGood (ind j) z ∧
      ∀ (u : D₀) (p : PT), ‖d.cellSource hj z u p‖ ≤ A^e*‖u‖) :
    ∀ᵐ z ∂ν₀, ‖Reading.report (d.site hj).positive (d.current hj hk X z) p‖ ≤
      ‖Reading.report (d.site hj).positive (d.current hj (hi.trans hk) X z) p‖ +
      (scaling w A (r₀) X)*(d.hiddenBatch hk X i E z + A^D * ‖d.hitSum hk X i D p.2 z‖) := by
  let a := d.site hj
  let V := d.changeResponse X (hi.trans hk) hk (ind j)
  let t := s.scheduled d.fit d.small hj
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  have ht := a.positive
  have hr := d.fit.pos hj
  have ht₁ : a.S ≤ 1 := by
    rw [show a.S = (rad j)^2 from d.site_time hj]
    have hb : rad j ≤ 1 := (Real.log_le_iff_le_exp hr).mp (d.radius_upper hj) |>.trans
      (Real.exp_le_one_iff.mpr (by linarith only [s.pos]))
    exact pow_le_one₀ hr.le hb
  have hσ : 0 ≤ (scaling w A (r₀) X) := (Shot.factor_pos _ _ _ _).le
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hs := d.pulse_silent hk X hi t.bound t.arc hn p hg hγ hL hp
  filter_upwards [hs,d.change_batch hk hi X (ind j),hE] with z hz hz' hz₀
  let U := (h₀).jointRate (π₀) (ind j) z
  have hu : ‖U‖ ≤ Real.exp ((historyExponent m+16)*A) :=
    ((h₀).jointRate_bound _ t.bound z).trans ((hm _ t.bound).trans hv)
  obtain ⟨hl,hh⟩ := hd (norm_nonneg U) hu
  rw [d.point_delta hj hk hi]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ht.le _)]
  by_cases hb : z ∈ E
  · have hc := point_crude_fee ht ht₁ hσ (norm_nonneg (d.batchSize hk X i z)) (norm_nonneg U) hz' hh
    refine (mul_le_mul_of_nonneg_left (point_rough a V z p (hp z))
      (pow_nonneg ht.le 3)).trans (hc.trans (mul_le_mul_of_nonneg_left ?_ hσ))
    rw [hiddenBatch,indicator_of_mem hb]
    have hA := s.pos
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨h₀',h₁⟩ := hz₀ hb
  have hc := d.pulseLine_small hj z p (fun u => h₁ u p) (pow_nonneg s.pos.le e)
  have hA := s.pos
  have hf := point_fee ht ht₁ hL.le hσ (norm_nonneg (d.batchSize hk X i z)) (norm_nonneg (d.hitSum hk X i D p.2 z))
    (norm_nonneg U) (Real.exp_pos (-(γ*A^2))).le (show Real.exp (-42*A) ≤ 1 from Real.exp_le_one_iff.mpr (by linarith only [s.pos]))
    (by linarith only [s.large]) he hz' hc hl
  rw [hiddenBatch,indicator_of_not_mem hb,norm_zero,mul_zero,add_zero]
  refine le_trans ?_ hf
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le 3)
  refine (hz h₀' (ha z)).trans ?_
  have hhit := mul_le_mul_of_nonneg_left (Real.le_norm_self (d.hitSum hk X i D p.2 z)) hσ
  exact add_le_add (mul_le_mul_of_nonneg_left hhit (norm_nonneg (d.pulseLine a (ind j) z p)))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hhit (norm_nonneg U))) (by positivity))

end Board
end Gauge
end Critical.Shield.Method.Vary
