import Critical.SpatialTotalFourth
import Critical.SpatialTotalKernelGauge
import Critical.SpatialFourthFibres
import Critical.MeterReplay
import Critical.MeterEnergy
import Critical.PivotRatio
import Critical.RollingThrough
import Critical.StripAlong
import Critical.StripAllInward

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalTrueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
private theorem physical_window_arc {τ τ' : ℝ} (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (he : τ = τ') (hj : j ≤ r.k) (ht : t ∈ r.arc j)
    (hu : t < r.logPoint r.k) (hv : t < p.logPoint p.k) :
    j ≤ p.k ∧ t ∈ p.arc j ∧ ∀ l ≤ j, r.t l = p.t l := by
  subst τ'
  have hr : j < r.k := hj.lt_of_ne (by
    intro heq
    subst j
    exact (not_le.mpr hu) ht.1)
  have hp : j < p.k := lt_of_not_ge fun h =>
    (not_le.mpr hv) (((p.log_before r le_rfl (h.trans_lt hr)).trans (r.logPoint_mono h)).trans ht.1)
  refine ⟨hp.le,⟨(p.log_before r hp.le hr).trans ht.1,?_⟩,fun l hl =>
    le_antisymm (r.clock_before p (hl.trans hj) (hl.trans_lt hp))
      (p.clock_before r (hl.trans hp.le) (hl.trans_lt hr))⟩
  rcases eq_or_lt_of_le (show j+1 ≤ p.k from hp) with h|h
  · rw [h]
    exact hv.le
  exact ht.2.trans (r.log_before p hr h)


theorem matched_physical (v : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j) (hy : t < -β*(-w.1)) :
    let a := v.sample w.2.1
    Face a t j ∧ a.pre j = h.stage j ∧ a.τ = s.startTime := by
  intro a
  let b := s.rolling (-w.1) w.2.1
  have hh : Sync b a := s.rolling_sync v _ hl he
  have hb : t < b.r.logPoint b.r.k := by
    rw [final_radius]
    exact hy.trans_le (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.setup.beta.le))
  have ha : t < a.r.logPoint a.r.k := by
    rw [final_radius]
    exact hy
  obtain ⟨h₁,h₂,h₃⟩ := physical_window_arc b.r a.r hh.start (show j ≤ b.r.k from hj) ht hb ha
  have hs : b.pre j = h.stage j := by
    change (s.rolling (-w.1) w.2.1).pre j = _
    rw [← s.fixed_rolling hl]
    rfl
  exact ⟨⟨h₁,h₂⟩,(hh.phase j h₃).symm.trans hs,hh.start.symm⟩

theorem true_fibres [StandardBorelSpace Ω] [Nonempty Ω]
    (j : ℕ) {E : Set (Space Ω)} (hE : MeasurableSet E) :
    ∃ B, MeasurableSet B ∧ (ν₀).real B ≤ (supply P).real E ∧
      ∀ z ∉ B, ∃ u ∉ E, (h.stage j).A u = h.layer j z := by
  have ht := h.deck_measurable j
  have he := m.restore_law W φ h.data.i s.grid j
  obtain ⟨B,hB,hp,hb⟩ := Tangent.Cylindrical.record_fibres ht
    (ht.comp (restore_measurable W)) he hE
  refine ⟨B,hB,hp,?_⟩
  intro z hz
  obtain ⟨u,hu,he⟩ := hb z hz
  refine ⟨u,hu,?_⟩
  rw [layer,← h.play_eq,← h.play_eq,he]
  rfl

theorem true_inverse (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j) (z : ℕ → Ω) :
    IsDomainInverse (Local.op (matrixHeat h.data.G h.cube) (h.layer j z) (Real.exp t ^ 2))
      ((h.contact hj ht).G z) := by
  rw [Local.op,Screen.corr_radius _ (Real.exp_pos _),Real.log_exp]
  exact (h.contact hj ht).inverse z

theorem true_arc_time (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j) :
    (h.contact hj ht).S = Real.exp t^2 := by
  change Real.exp (- -t)^2 = _
  rw [neg_neg]

def HeatCharge (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (τ M D C : ℝ) :=
  ∀ f : UnitTorusL2, ‖f‖ ≤ C →
    (∀ᵐ x ∂(volume : Measure UnitTorus), ‖f x‖ ≤ C/a.S) →
    Spatial.Fourth.Charge (a.G z f) τ a.S M D a.S

theorem HeatCharge.mono {a : Contact (ℕ → Ω) β} {z : ℕ → Ω} {τ D D' : ℝ}
    (h : HeatCharge a z τ M D C) (hd : D ≤ D') : HeatCharge a z τ M D' C := by
  intro f hf hp
  have hh := h f hf hp
  refine ⟨hh.power.mono (mul_le_mul_of_nonneg_right hd (sq_nonneg _)),?_⟩
  intro σ n hσ hn h₁ h₂ h₃ h₄
  filter_upwards [hh.smooth hσ hn h₁ h₂ h₃ h₄] with y hy using hy.trans hd

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem true_arc (hc : Spatial.Deep.ScarceAt ζ₀ W φ m 2 B J T)
    (hη : 0 < η) (hC : 0 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (v : Gauge W φ m B (-w.1)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
      AdmissibleRecord W φ q m 2 B J (v.sample w.2.1) →
      Inward (v.sample w.2.1) P R T → Through (s.rolling (-w.1) w.2.1) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, HeatCharge (h.contact hj ht) z s.startTime M (Real.exp (η*M)) C := by
  let D := max C (C/β)
  have hc' : 0 ≤ D := hC.trans (le_max_left _ _)
  filter_upwards [hc.joint_resolved hc' hη] with M hm A s w h v j R t hj ht hM hl he hy ha hi hp
  obtain ⟨hf,hu,hτ⟩ := h.matched_physical v hl he hj ht hy
  have hs := ((s.through v w.2.1 hl he hy).mp hp).near
    (by linarith only [hi.large]) hi.gap hf
  have hm' : (v.sample w.2.1).i.length = M := (record_length v.pos w.2.1).trans hM
  obtain ⟨E,hE,hp',hv⟩ := hm hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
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

end Room
end Gauge
end Critical.Shield.Method.Vary

