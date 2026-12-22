import PaperAlignment.PowerLensImmediateSupport
import Critical.SpatialRestartMute
import PaperAlignment.CrudeMotions

/-! The projection of the true sum, controlled by the local absolute sum. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateProjectspatialRestartMuteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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




local instance ulImmediateProjectspatialRestartMuteSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulImmediateProjectspatialRestartMuteBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "rslot" => level s N θ k
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "extent" => A^3 * rad k
set_option Elab.async false

variable (b₀ : Seed.Cover ρ) (j₀ : Fin b₀.n)

theorem immediate_zero (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.WideGuard hk i D) (hr : ρ ≤ 2*A^3*rad k)
    (t : UnitTorus) {p : Links N A θ k} (hp : p ∈ d.batch hk i)
    (hmiss : hits D (b₀.center j₀) t p = 0) :
    ∀ᵐ z ∂ν₀, crudeCell b₀ j₀ ((d.motion hk X).perturb.term t p z) = 0 := by
  let V := (d.motion hk X).perturb
  let B := (d.pairs hk).stencil (endLevel)
  let Y := (d.motion hk X).measures
  obtain ⟨hp',hi⟩ := Finset.mem_filter.mp hp
  have he : A^D/lattice N A θ k p.1.1.1 ≤ dist (b₀.center j₀) (place p.1 t) := by
    by_contra! h
    simp only [hits,if_pos h,one_ne_zero] at hmiss
  have hh : A^D/2/2 ≤ A^D/2 := by
    have := s.pos
    exact half_le_self (by positivity)
  obtain ⟨hf,hu⟩ := Lattice.immediate_far b₀ j₀ (level:=fun a => level s N θ a)
    (d.grids hk) (endLevel) t (hg.grid.trans hh) p hp' (hr.trans (hg.span p.1.1.1 hi)) he
  filter_upwards [(Y.realize W B).identity p.1 t] with z hz
  have h₁ : crudeCell b₀ j₀ (V.h t p.2) = 0 := hf
  have h₂ : crudeCell b₀ j₀ (V.primitive t p.1 z) = 0 := by
    change crudeCell b₀ j₀ ((Y.realize W B).U p.1 t z) = 0
    rw [hz]
    exact hu _
  change crudeCell b₀ j₀ (V.term t p z) = 0
  simp only [Motion.term,map_smul,map_sub,h₁,h₂,smul_zero,sub_zero]

theorem immediate_zero_ae (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.WideGuard hk i D) (hr : ρ ≤ 2*A^3*rad k)
    {p : Links N A θ k} (hp : p ∈ d.batch hk i) :
    ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus), hits D (b₀.center j₀) t p = 0 →
      crudeCell b₀ j₀ ((d.motion hk X).perturb.term t p z) = 0 := by
  letI : MeasurableSpace (D₀) := borel _
  letI : BorelSpace (D₀) := ⟨rfl⟩
  let V := (d.motion hk X).perturb
  let T (a : (ℕ → Ω) × UnitTorus) := V.term a.2 p a.1
  have hh : Measurable T :=
    (Even.Pieces.measured_term W (d.motion hk X).measures
      ((d.pairs hk).stencil (endLevel)) p).measurable
  have hm : MeasurableSet {a : (ℕ → Ω) × UnitTorus |
      hits D (b₀.center j₀) a.2 p = 0 → crudeCell b₀ j₀ (T a) = 0} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun ((hits_meas D _ p).comp measurable_snd)
      measurable_const).compl.union
      (measurableSet_eq_fun ((crudeCell b₀ j₀).continuous.measurable.comp hh) measurable_const)
  refine (Measure.ae_ae_comm (p:=fun z t =>
    hits D (b₀.center j₀) t p = 0 → crudeCell b₀ j₀ (T (z,t)) = 0) hm).mpr ?_
  filter_upwards with t
  by_cases he : hits D (b₀.center j₀) t p = 0
  · exact (d.immediate_zero b₀ j₀ hk X hg hr t hp he).mono fun _ hz _ => hz
  · exact .of_forall fun _ h => (he h).elim

theorem immediate_projection (hi : i ≤ k) (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.WideGuard hk i D) (hr : ρ ≤ 2*A^3*rad k) :
    ∀ᵐ z ∂ν₀, ‖crudeCell b₀ j₀ (d.completeNoise hk X z -
      d.completeNoise (hi.trans hk) X z)‖ ≤ (scaling w A (r₀) X)*d.hitSum hk X i D (b₀.center j₀) z := by
  have he := fun p hp => d.immediate_zero_ae b₀ j₀ hk X hg hr (p:=p) hp
  filter_upwards [d.prefix_average hi hk X,d.hits_integrable hk X D (b₀.center j₀),
    d.term_integrable hk X,ae_all_iff.mpr (fun p => ae_all_iff.mpr (he p))] with z hz hI ht he
  have hc : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hsum : Integrable (fun t => ∑ p ∈ d.batch hk i, (d.motion hk X).perturb.term t p z) volume :=
    integrable_finset_sum _ (fun p hp => ht p (Finset.mem_filter.mp hp).1)
  rw [completeNoise,completeNoise,←smul_sub,map_smul,norm_smul,Real.norm_of_nonneg hc.le,
    hz,←ContinuousLinearMap.integral_comp_comm (crudeCell b₀ j₀) hsum]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hI i) ?_) hc.le
  filter_upwards [ae_all_iff.mpr (fun p => ae_all_iff.mpr (he p))] with t he
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  by_cases h : hits D (b₀.center j₀) t p = 0
  · rw [he p hp h,h,zero_mul,norm_zero]
  have h' : hits D (b₀.center j₀) t p = 1 := by
    unfold hits at h ⊢
    split
    · rfl
    · rename_i h'
      exact (h (if_neg h')).elim
  rw [h',one_mul]
  exact crudeCell_norm _ _ _


end Board
end Gauge
end Critical.Shield.Method.Vary
end
