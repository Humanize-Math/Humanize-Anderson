import Critical.AnnulusPowerBoard
import Critical.TransitFlatIdentity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerSixteenBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

theorem base_arc16 (hc : Spatial.Deep.Sixteen ζ₀ W φ m 2 B J T)
    (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ -β*A → AdmissibleRecord W φ q m 2 B J (s.sample x) →
      Inward (s.sample x) P R T → Through (s.sample x) P (-β*A) R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*A)) ∧
        ∀ z ∉ E, PowerArc16 (h.contact hj ht) z (A^η) C := by
  let D := max C (C/β)
  have hc' : 0 < D := hC.trans_le (le_max_left _ _)
  filter_upwards [hc hc' hη] with A hm s x h j R t hj ht hy ha hi hp
  have hf : Face (s.sample x) t j := by
    rw [← s.rolling_at_base x]
    exact ⟨hj,ht⟩
  have hu : (s.sample x).pre j = h.stage j := by
    have hg (M : ℝ) (hp : 0 < M) (he : M = A) :
        (s.sample x).pre j = (s.fixedCourse hp x).pre j := by
      subst M
      rw [s.fixed_at_base]
    exact hg _ h.pos (neg_neg A)
  have hg : Through (s.sample x) P t R :=
    fun k hk t' ht' hu => hp k hk t' ht' (hu.trans hy)
  have hs := hg.near (by linarith only [hi.large]) hi.gap hf
  have hm' : (s.sample x).i.length = A := record_length s.pos x
  obtain ⟨E,hE,hp',hv⟩ := hm hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
  obtain ⟨E',hE',hu',hv'⟩ := h.true_fibres j hE
  refine ⟨E',hE',hu'.trans hp',?_⟩
  intro z hz f h₀
  obtain ⟨u,hu₀,he'⟩ := hv' z hz
  let y := h.contact hj ht
  have hi' := hv u hu₀ h.cube (y.G z)
  rw [hu,he',← h.true_arc_time hj ht] at hi'
  have hg : ‖y.G z f‖ ≤ y.S*D :=
    ((y.G z).le_opNorm f).trans ((mul_le_mul_of_nonneg_right (y.solve z).choose_spec.2 (norm_nonneg f)).trans
      ((mul_le_mul_of_nonneg_left h₀ (div_pos y.positive q.beta).le).trans (by
        rw [div_mul_eq_mul_div,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) y.positive.le)))
  rw [show (h.contact hj ht).S^2 = Real.exp t^4 by rw [h.true_arc_time hj ht];ring]
  refine hi' ?_ f hg (h₀.trans (le_max_left _ _))
  · rw [h.true_arc_time hj ht]
    exact h.true_inverse hj ht z

end Room
end Gauge
end Critical.Shield.Method.Vary
