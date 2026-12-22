import PaperAlignment.PowerLensContactActual
import PaperAlignment.PowerLensContactDepth
import Critical.AnnulusFrozenItem

/-! Conditional payment at the transport order for the actual uncentered
    Gaussian motion, including the Ornstein–Uhlenbeck primitive. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensImmediateBill : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall

variable {ρ a b r N₁ Q : ℝ} {S : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}

theorem immediate_pieces (hA : 0 < A) (h : Even.Pieces W ρ 128 Y a b r)
    (hs : MeasurableSet S)
    (he : ∀ u, Cloud.SmallConclusion ν₀ (rawInfo W (Metric.closedBall u ρ)).space S A N₁ Q) :
    Capped ((ν₀).restrict S) 128 Y (A^(-N₁/128)*a+Real.exp (-Q*A/256)*b+r) := by
  obtain ⟨Λ,m,π,Y,R,hY,hy,hl,h₁,h₂,hr,he₁⟩ := h
  letI : MeasurableSpace Λ := m
  let G (q : (ℕ → Ω) × Λ) := S.indicator (Y q.2) q.1
  have hg : Measurable G := by
    have hu : G = (Prod.fst ⁻¹' S : Set ((ℕ → Ω) × Λ)).indicator
        (fun q => Y q.2 q.1) := by
      funext q
      by_cases h : q.1 ∈ S <;> simp [G,h]
    rw [hu]
    exact (hY.comp measurable_swap).indicator (hs.preimage measurable_fst)
  have he' (t : Λ) : Bound ν₀ 128 (fun z => G (z,t)) (A^(-N₁/128)*a+Real.exp (-Q*A/256)*b) := by
    obtain ⟨u,hu⟩ := hl t
    have hu' : Measurable[(rawInfo W (Metric.closedBall u ρ)).space] (fun z => ‖Y t z‖) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hy _ _)] using hu
    exact contact_conditional hA hs (he u) hu' (h₁ t) (h₂ t)
  have hn : (128:ℕ) ≠ 0 := by decide
  have ht : Nonempty Λ := by
    by_contra ht
    have hu : (Set.univ : Set Λ) = ∅ := Set.Subset.antisymm
      (fun t _ => (ht ⟨t⟩).elim) (Set.empty_subset _)
    exact one_ne_zero ((measure_univ (μ := (π : Measure Λ))).symm.trans (by rw [hu,measure_empty]))
  obtain ⟨t⟩ := ht
  have hm' := (Bound.sections (ρ:=(π : Measure Λ)) hn (he' t).pos
    hg.aestronglyMeasurable he').avg hn
  refine ⟨_,(hm'.add hr.norm hn).mono_measure Measure.restrict_le_self,?_⟩
  filter_upwards [ae_mono Measure.restrict_le_self he₁,ae_restrict_mem hs] with z hz hx
  simp only [G,Set.indicator_of_mem hx]
  exact hz.trans (add_le_add le_rfl (le_abs_self (R z)))

variable {i l lo D v e : ℕ} {a₁ : ℝ}
local notation "σ₀" => scaling w A (r₀) X

theorem immediate_hit (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hrest : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D v) (hh : 0 ≤ H) (hσ₀ : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    (hi : lo ≤ i) (x : UnitTorus) (hs : MeasurableSet S)
    (he : ∀ u, Cloud.SmallConclusion ν₀
      (rawInfo W (Metric.closedBall u (sensorRadius s l))).space S A N₁ Q) :
    Capped ((ν₀).restrict S) 128
      (fun z => (σ₀)*d.hitSum h.last X i D x z)
      (A^(-N₁/128)*(A^(overhead θ D + e)*H)+
        Real.exp (-Q*A/256)*(Real.exp ((L+14)*A)*H)+(A^(36+v))⁻¹*H) := by
  have ht := d.hit_price (l:=l) (D:=D) h.last X hi h.one (Real.exp_pos (L*A)).le 15 x
  have hp : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine immediate_pieces s.pos (d.paid_entry h hrest hm hh hσ₀ ha ht ?_) hs he
  filter_upwards with z
  have hA := s.pos
  simp only [norm_mul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (pow_nonneg hA.le D)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (d.fit.positive.le.trans d.fit.low))) hp.le


end Board
end Gauge
end Critical.Shield.Method.Vary
end
