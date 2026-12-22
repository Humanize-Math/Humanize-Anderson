import Critical.TransitArcGreenVisible
import Critical.TransitArcGreenInputs
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenPickFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenPickSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenPickBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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


local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)

def OldMajor (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ)
    (p : PT) (ρ a₁ a₂ : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∃ (F : Pieces.Tape → ℝ) (Q : (ℕ → Ω) → ℝ),
    RawMajor W ρ 128 F a₁ a₂ (ε₀) ∧ Bound ν₀ 128 Q ((ε₀)/2) ∧
    ∀ᵐ z ∂d.pointLaw k, z ∉ E → ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ‖Reading.report (d.site hj).positive (d.current hj (hi.trans hk) X z) p‖ ≤
        scaling w A (r₀) X*(‖F (Pieces.project W z)‖+‖Q z‖)

theorem point_alternatives (hj : j ≤ endIndex) (hk : k ≤ endIndex)
    (hjk : j ≤ k) (hr : Regime C N θ) (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (hdep : m.dependency ≤ A)
    (hA : 12 ≤ A) (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg (d.site hj) z x A L γ)
    (hd : PulsePrice m A L γ) (hc : d.Channels) (ha : d.NoiseAgrees j)
    (he : e+1 ≤ hop) (hr' : k-lo ≤ r+2) (h : d.RowSource hj e)
    (X : TangentV) (p : PT) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((u₀)*A)) ∧
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo, ∀ hi : i ≤ k,
      ‖Reading.report (d.site hj).positive (d.current hj hk X z) p‖ ≤
      ‖Reading.report (d.site hj).positive (d.current hj (hi.trans hk) X z) p‖ +
      (scaling w A (r₀) X)*(d.hiddenBatch hk X lo E z + A^hop * ‖d.hitSum hk X lo hop p.2 z‖) := by
  obtain ⟨E,hE,he',hh⟩ := h
  refine ⟨E,hE,he',ae_all_iff.mpr fun i => ?_⟩
  by_cases hv : lo ≤ i ∧ i ≤ k
  · let t := s.scheduled d.fit d.small hj
    have hu := d.fit.positive.le.trans d.fit.low
    have hS : s.grid.t (ind j) ≤ (d.site hj).S := (s.grid.onArc t.bound t.arc).before
    have hv' : (d.site hj).S ≤ A^(4*(r+2))*(rad i)^2 := by
      rw [d.site_time]
      exact (pow_le_pow_left₀ (d.fit.pos hj).le (d.fit.site_le hr hjk hk) 2).trans
        ((d.fit.site_ratio hr hv.2 hk).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hu (by omega)) (sq_nonneg _)))
    have hg := d.pulse_radii hr hk hv.2 hw hn t.bound hφ hm hdep hA hS hv'
    have hσ : 0 ≤ (scaling w A (r₀) X) := (Shot.factor_pos _ _ _ _).le
    filter_upwards [d.point_visible hj hk hv.2 X p hg hγ hL hp hd hc ha he hh,
      d.batch_mono hk X lo hop p.2 E] with z hz hz'
    exact fun _ _ => hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hz' i hv.1).1 (mul_le_mul_of_nonneg_left (hz' i hv.1).2
        (pow_nonneg s.pos.le _))) hσ))
  exact .of_forall fun _ h h' => (hv ⟨h,h'⟩).elim

theorem point_major (hj : j ≤ endIndex) (hk : k ≤ endIndex)
    (hn : annularGain A 128 ≤ Real.exp (13*A))
    (p : PT) (h : d.OldMajor hj hk X lo p (R₀) a₁ a₂ E)
    (hb : ∃ T, MeasurableSet T ∧ (ν₀).real T ≤ Real.exp (-256*((u₀)*A)) ∧
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo, ∀ hi : i ≤ k,
      ‖Reading.report (d.site hj).positive (d.current hj hk X z) p‖ ≤
      ‖Reading.report (d.site hj).positive (d.current hj (hi.trans hk) X z) p‖ +
      (scaling w A (r₀) X)*(d.hiddenBatch hk X lo T z + A^D * ‖d.hitSum hk X lo D p.2 z‖)) :
    ∃ Z : (ℕ → Ω) → ℝ, d.NextCost hk X l lo D a₁ a₂ 15 Z ∧
      ∀ᵐ z ∂d.pointLaw k, z ∉ E →
        ‖Reading.report (d.site hj).positive (d.current hj hk X z) p‖ ≤ (scaling w A (r₀) X)*‖Z z‖ := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  obtain ⟨T,hm,he,ht⟩ := hb
  let U z := ‖F (Pieces.project W z)‖ + ‖Q z‖ + d.hiddenBatch hk X lo T z
  let Z z := U z + A^D*‖d.hitSum hk X lo D p.2 z‖
  have hA := s.pos
  have hu : Bill W (R₀) a₁ a₂ (Real.exp (-16*A)) 1 U := by
    have hb := hQ.norm.add (d.loose_batch hk X lo hn hm he) (by decide)
    rw [add_halves] at hb
    unfold Bill
    simp only [one_mul]
    refine ⟨F,_,hF,hb,.of_forall fun z => ?_⟩
    unfold U
    rw [add_assoc]
    exact (norm_add_le _ _).trans (add_le_add (norm_norm _).le le_rfl)
  refine ⟨Z,⟨U,_,?_,⟨d.hit_list hk X (le_refl lo) D p.2⟩,?_⟩,?_⟩
  · have hs : Real.exp (-16*A) ≤ Real.exp (-15*A) := Real.exp_le_exp.mpr (by linarith only [s.pos])
    unfold Bill at hu ⊢
    simp only [one_mul] at hu ⊢
    exact Allowance.mono hu le_rfl le_rfl hs hs
  · exact .of_forall fun z => (norm_add_le _ _).trans
      (add_le_add le_rfl (Real.norm_of_nonneg (by positivity)).le)
  have ht' := ae_restrict_of_ae (s:=((h₀).safe (ind k))) ht
  filter_upwards [hh,ht'] with z hz hz'
  intro hz₀
  obtain ⟨i,hi,hi',hv⟩ := hz hz₀
  refine (hz' i hi hi').trans ((add_le_add hv le_rfl).trans ?_)
  rw [←mul_add,←add_assoc]
  exact mul_le_mul_of_nonneg_left (Real.le_norm_self (Z z)) (Shot.factor_pos _ _ _ _).le

end Board
end Gauge
end Critical.Shield.Method.Vary
