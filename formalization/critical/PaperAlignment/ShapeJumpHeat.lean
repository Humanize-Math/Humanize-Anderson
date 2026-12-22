import PaperAlignment.ShapeMovedJoint
import PaperAlignment.ShapeDriftControl
import Critical.SpatialTotalTrue

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeHeatAt : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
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

open TwoLoop.Return.FinitePart (segment)
open Alarm.OffBall.Source
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem shape_true_arc (hc : Spatial.Deep.SegmentScarceAt ζ₀ W φ ψ m 2 B J T)
    (hη : 0 < η) (hC : 0 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {A : ℝ} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      (v : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B (-w.1)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
      AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m 2 B J (v.sample w.2.1) →
      Inward (v.sample w.2.1) P R T → Through (s.rolling (-w.1) w.2.1) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, HeatCharge (h.contact hj ht) z s.startTime M (Real.exp (η*M)) C := by
  let D := max C (C/β)
  have hc' : 0 ≤ D := hC.trans (le_max_left _ _)
  filter_upwards [hc.joint_resolved hc' hη] with M hm tₛ htₛ A s w h v j R t hj ht hM hl he hy ha hi hp
  obtain ⟨hf,hu,hτ⟩ := h.matched_physical v hl he hj ht hy
  have hs := ((s.through v w.2.1 hl he hy).mp hp).near
    (by linarith only [hi.large]) hi.gap hf
  have hm' : (v.sample w.2.1).i.length = M := (record_length v.pos w.2.1).trans hM
  obtain ⟨E,hE,hp',hv⟩ := hm htₛ hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
  obtain ⟨E',hE',hu',hv'⟩ := h.true_fibres j hE
  refine ⟨E',hE',hu'.trans hp',?_⟩
  intro z hz f h₀ h₁
  obtain ⟨u,hu₀,he'⟩ := hv' z hz
  let y := h.contact hj ht
  have hi' := hv u hu₀ h.cube (y.G z)
  rw [hτ,hu,he',← h.true_arc_time hj ht] at hi'
  have hg : ‖y.G z f‖ ≤ y.S*D :=
    ((y.G z).le_opNorm f).trans ((mul_le_mul_of_nonneg_right (y.solve z).choose_spec.2 (norm_nonneg f)).trans
      ((mul_le_mul_of_nonneg_left h₀ (div_pos y.positive q.beta).le).trans (by
        rw [div_mul_eq_mul_div,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) y.positive.le)))
  refine hi' ?_ f hg (h₀.trans (le_max_left _ _)) ?_
  · rw [h.true_arc_time hj ht]
    exact h.true_inverse hj ht z
  filter_upwards [h₁] with x hx using hx.trans
    (div_le_div_of_nonneg_right (le_max_left _ _) y.positive.le)

theorem shape_heat (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    (hc : SegmentClipping W φ ψ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {η C : ℝ}, 0 < η → 0 ≤ C →
      ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
      ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
        {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → t ≤ -A/100 →
        Through (s.rolling A w.2.1) P (-A/100) (2*R) →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(8*ζ₀.val)*A) ∧
          ∀ z ∉ E, HeatCharge (h.contact hj ht) z s.startTime A (Real.exp (η*A)) C := by
  obtain ⟨K,hK,hm,hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((segment_peel_control W φ ψ m 2 (by norm_num) hf hb hT).and
    (segment_all_inward W φ ψ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hin] with R hr
  intro J
  obtain ⟨e,he⟩ := hpeel J (6*(2*R))
  have hs := Spatial.Deep.segment_scarcity he (by norm_num) hb hf hc hT hh hK hk' hm
  intro η C hη hC
  filter_upwards [hr J (6*(2*R)) le_rfl,shape_true_arc hs hη hC]
    with A hi ht₀ tₛ htₛ s w a j t hj ht hw hx hy hv
  subst A
  have ha := s.valid hx
  have he' := s.at_length w.2.1
  have hβ : t < -β*(-w.1) := by
    linarith only [hy,s.pos,mul_le_mul_of_nonneg_right hu s.pos.le]
  obtain ⟨E,hE,hp',hh'⟩ := ht₀ htₛ a s hj ht rfl le_rfl rfl hβ ha (hi htₛ _ he' ha)
    (fun i h y h' ht' => hv i h y h' (ht'.trans hy))
  exact ⟨E,hE,hp'.trans_eq (by congr 1;ring),hh'⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end
