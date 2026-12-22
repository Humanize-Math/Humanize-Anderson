import PaperAlignment.EarlierRange
import PaperAlignment.EarlierRemote

/-! A single Lᵖ error dominates the spatially remote part for
all allowed earlier indices, even when the index is selected
after the sample is observed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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
variable {κ γ : ℝ} {lo D : ℕ}

theorem batch_monotone (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ) :
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo, ‖d.batchSize hk X i z‖ ≤ ‖d.batchSize hk X lo z‖ := by
  filter_upwards [d.term_integrable hk X] with z ht i hi
  have hb (i : ℕ) : Integrable (fun t => ∑ e ∈ d.batch hk i,
      ‖(d.motion hk X).perturb.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht e (Finset.mem_filter.mp h).1).norm)
  refine le_trans ?_ (Real.le_norm_self _)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d.batchSize hk X i z from
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))]
  exact integral_mono (hb i) (hb lo) fun _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (d.batch_subset hk hi) (fun _ _ _ => norm_nonneg _)

theorem remote_batch (hk : k < endIndex) (X : TangentV) (hp : p ≠ 0)
    (ha : annularGain A p ≤ Real.exp (13*A)) {K₂ G : ℝ} (hg : 0 ≤ G)
    {E : Set (ℕ → Ω)}
    (hb : ∀ x, d.ShortResponse hk.le X lo D x E G (Real.exp (-(K₂+23)*A))) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ p Y (Real.exp (-K₂*A)) ∧ ∀ x,
      ∀ᵐ z ∂ν₀, z ∉ E → ∀ i ≥ lo, ∀ hi : i ≤ k,
      ‖d.normalizedRow hk X x z‖ ≤ ‖d.earlierSlice hk.le hi X x z‖ +
      Y z + G * ‖d.hitSum hk.le X lo D x z‖ := by
  let c := Real.exp (-(K₂+23)*A)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have h := ((d.batch_total hk.le X lo hp ha).limit (by omega : p ≤ 2*p)).norm.scale c
  rw [Real.norm_of_nonneg hc,show c*Real.exp (23*A) = Real.exp (-K₂*A) by
    unfold c; rw [←Real.exp_add]; congr 1;ring] at h
  refine ⟨_,h,?_⟩
  intro x
  have hs : ∀ᵐ z ∂ν₀, ∀ i, ∀ hi : lo ≤ i, ∀ hi' : i ≤ k, z ∉ E →
      ‖d.normalizedRow hk X x z‖ ≤ ‖d.earlierSlice hk.le hi' X x z‖ +
      c * ‖d.batchSize hk.le X i z‖ + G * ‖d.hitSum hk.le X i D x z‖ := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases h : lo ≤ i ∧ i ≤ k
    · exact (d.batch_price hk h.2 x hg hc (d.response_subset h.1 (hb x))).mono
        (fun _ hz _ _ => hz)
    exact .of_forall fun _ h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)
  filter_upwards [hs,d.batch_monotone hk.le X lo,d.batch_mono hk.le X lo D x E]
    with z hz h₁ h₂ he i hi hi'
  exact (hz i hi hi' he).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h₁ i hi) hc))
    (mul_le_mul_of_nonneg_left (h₂ i hi).2 hg))

#print axioms remote_batch

end Board
end Gauge
end Critical.Shield.Method.Vary