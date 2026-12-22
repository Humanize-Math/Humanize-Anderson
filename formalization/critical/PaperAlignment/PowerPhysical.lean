import PaperAlignment.PowerSolved
import PaperAlignment.PowerActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerEvenReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room

open Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial Spatial.Quartic Spatial.Quartic.Moment
variable (eP : ℕ)
theorem power_ready_even (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (64*(Spatial.Deep.bump ζ₀).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ l in atTop, ∀ J : ℝ,
      Spatial.Deep.AllEven eP ζ₀ W φ m 2 B J ((rateAt l).height φ β J) := by
  filter_upwards [Spatial.Deep.all_scarce W φ m 2 (by norm_num) family hh hB hc hδ hβ hT,
    uniform_tailed16 W φ m 2 (by norm_num) family hB hT] with l hs hp
  intro J
  obtain ⟨e,he,hz⟩ := hp J
  exact Spatial.Deep.solvedEven eP (hs J) (Spatial.Quartic.moderate_flags_even eP he family.profiles family.moving (by norm_num) hB hz)

variable [StandardBorelSpace Ω] [Nonempty Ω]
def PowerArcEven (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (D C : ℝ) :=
  ∀ f : UnitTorusL2, ‖f‖ ≤ C → MassPower (a.G z f) (order eP) (D*a.S^2)

theorem base_arc_even (hc : Spatial.Deep.AllEven eP ζ₀ W φ m 2 B J T)
    (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ -β*A → AdmissibleRecord W φ q m 2 B J (s.sample x) →
      Inward (s.sample x) P R T → Through (s.sample x) P (-β*A) R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*A)) ∧
        ∀ z ∉ E, PowerArcEven eP (h.contact hj ht) z (A^η) C := by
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


namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 570000
local notation "ν" => (volume : Measure UnitTorus)


open Quartic.Moment
open Trajectory.FirstContact Method.Vary.Gauge.Room

theorem contact_output_even (eP : ℕ) {Ω : Type} [MeasurableSpace Ω] {β C D r : ℝ}
    {a : Contact (ℕ → Ω) β} {z : ℕ → Ω} (hr : a.S = r^2) (hD : 1 ≤ D)
    (h : PowerArcEven eP a z D C) {f : UnitTorusL2} (hf : ‖f‖ ≤ C) :
    ∀ p : ℕ, 2 ≤ p → p ≤ order eP →
      MassPower (a.G z f) p (((C/β)^2+1)*r^4*D) := by
  have h₀ : ‖a.G z f‖ ≤ a.S*C/β := by
    refine ((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 f).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf a.positive.le) a.pos.le
  have h₂ : MassPower (a.G z f) 2 ((C/β)^2*r^4) := by
    refine ⟨(Lp.memLp _).integrable_norm_pow (p:=2) (by decide),?_⟩
    rw [← input_square]
    refine (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans_eq ?_
    rw [hr]
    ring
  intro p hl hk
  have hmax : MassPower (a.G z f) (order eP) (D*a.S^2) := h f hf
  refine (h₂.between hmax hl hk).mono ?_
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (C/β)^2*r^4)]

end Critical.Shield.Spatial

