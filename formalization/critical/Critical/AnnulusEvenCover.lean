import Critical.AnnulusEvenArc

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



open Room


variable {l : ℕ}

def SensorPrice (d : Board s w N θ M) (X : TangentV) (k l : ℕ) (H c : ℝ) :=
  ∃ E : Set (ℕ → Ω), MeasurableSet E ∧
    (ν₀).real E ≤ Real.exp (-256*((c+11)*A)) ∧
    ∃ F : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry F) ∧
      (∀ z x,0 ≤ F z x) ∧ (∀ z,∃ b : ℝ, ∀ x,F z x ≤ b) ∧
      (∀ x, Even.Bound (d.pointLaw k) 128 (fun z => F z x) ((A^32)⁻¹*H)) ∧
      ∀ᵐ z ∂d.pointLaw k, z ∉ E → ∀ (hk : k ≤ endIndex) (x y : UnitTorus),
        d.room.self_of_nhds.mask l z x ≠ 0 → dist y x ≤ Real.sqrt (s.grid.t (l+1)) →
        d.sensor (X:=X) hk l z y ≤ F z y

theorem sensor_fill (hk : k ≤ endIndex) (hl : l < level s N θ k)
    {c : ℝ} (hh : d.Higher X 256 H c)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A))) (hb : Real.exp (-A) ≤ (A^32)⁻¹)
    (hr : d.SensorPrice X k l H c) :
    ∃ F : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry F) ∧
      (∀ z x,0 ≤ F z x) ∧ (∀ z,∃ b : ℝ, ∀ x,F z x ≤ b) ∧
      (∀ x, Even.Bound (d.pointLaw k) 128 (fun z => F z x) (2*((A^32)⁻¹*H))) ∧
      ∀ᵐ z ∂d.pointLaw k, ∀ (x y : UnitTorus), (h₀).mask l z x ≠ 0 →
        dist y x ≤ Real.sqrt (s.grid.t (l+1)) → d.sensor (X:=X) hk l z y ≤ F z y := by
  obtain ⟨E,hE,he,F,hF,h₁,h₂,h₃,h₄⟩ := hr
  have ht := hl.trans_le (s.scheduled d.fit d.small hk).bound
  obtain ⟨Y,hY,_,hy⟩ := d.sensor_envelope hk ht hp (by decide) hh hm ha
  have hx := (hY.short E he).indicator hE
  let G := fun z => ‖hx.measured.mk _ z‖
  have hg : Measurable G := hx.measured.stronglyMeasurable_mk.measurable.norm
  have hn : ∀ z, 0 ≤ G z := fun z => norm_nonneg _
  refine ⟨fun z y => F z y + G z,hF.add (hg.comp measurable_fst),
    fun z x => add_nonneg (h₁ z x) (hn z),?_,?_,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := h₂ z
    exact ⟨b+G z,fun x => add_le_add (hb x) le_rfl⟩
  · intro x
    have hu : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
    have hg' := hx.major hg.aestronglyMeasurable (hx.measured.ae_eq_mk.mono fun z hz => by
      change ‖‖hx.measured.mk _ z‖‖ ≤ _
      rw [norm_norm,←hz])
    refine ((h₃ x).add (hg'.mono_measure Measure.restrict_le_self) (by decide)).mono ?_
    rw [two_mul]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm _ H,←Real.exp_add,show (c+10)*A + -((c+11)*A) = -A by ring]
    exact mul_le_mul_of_nonneg_right hb hu
  · have hs : d.pointLaw k ≤ (ν₀).restrict ((h₀).safe l) :=
      Measure.restrict_mono (Shot.later_safe (h₀) hl.le) le_rfl
    filter_upwards [h₄,ae_mono hs hy,ae_mono (Measure.restrict_le_self (s:=(h₀).safe
      (level s N θ k))) hx.measured.ae_eq_mk] with z hz hz' hmk
    intro x y h₅ h₆
    by_cases h : z ∈ E
    · refine (hz' y).trans ((le_abs_self _).trans ?_)
      refine (le_of_eq ?_).trans (le_add_of_nonneg_left (h₁ z y))
      unfold G
      rw [←hmk,indicator_of_mem h,Real.norm_eq_abs]
    exact (hz h hk x y h₅ h₆).trans (le_add_of_nonneg_right (hn _))

end Board
end Gauge
end Critical.Shield.Method.Vary

