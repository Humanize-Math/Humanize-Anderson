import Critical.SpatialTrials

/-! The two measurements use the same generator, the same finite
set of layer times and the same sequence of masked operators. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (h : Available W φ d q m p B) (hv : RecordValid d q p)
  (ha : RecordBound W φ d q m p B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
  (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)


open Alarm ShortAt Alarm.Mass Trajectory.FirstContact Topology




open Spatial

theorem short_linked :
    Linked (shortCourse W φ d q m p h r) (experiment W φ d q m p h hv ha r hp) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl,fun _ => rfl⟩

def AnchorChecks (K ρ : ℝ) (z : Record.Box) {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) : Prop :=
  ∀ k, ∀ hk : r.Holds w k,
    Nonempty ((m.shortObservation W φ d q p h hv ha r hp hw hk).Anchors
      hw h₁ z (supply P) K ρ)

variable {W φ d q m} {J J' A A' H : ℝ}

theorem anchor_checks (h : ScarceAt W φ m L B J' A')
    (hh : SurveyBounds W φ m (L+1) B (Half.Domain W φ m L B J A) H)
    (hj : J ≤ J') (ha' : A ≤ A') (hd : d.s.β ≤ 10*q.δ) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ᶠ j in atTop, ∀ (p : Record.Point (scale j) L)
      (h : Available W φ d q m p B) (hv : RecordValid d q p)
      (ha : RecordBound W φ d q m p B)
      (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
      (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
      Half.Domain W φ m L B J A (shortCourse W φ d q m p h r) →
      ∀ {K ρ K₀ w : ℝ} (z : Record.Box) (hw : 0 < w) (h₁ : w ≤ 1),
      Real.exp (-scale j) ≤ w → K₀ ≤ K → K₁ ≤ K →
      m.AnchorChecks W φ d q p h hv ha r hp K₀ ρ z hw h₁ →
        m.PairedChecks W φ d q p h hv ha r hp K ρ z hw h₁ := by
  obtain ⟨K₁,h₁,hb⟩ := h.trials hh hj ha' hd
  refine ⟨K₁,h₁,?_⟩
  filter_upwards [scale_tendsto.eventually hb] with j h₀
  intro p h hv ha r hp hdom K ρ K₀ w z hw hu ht hk hK hh k l _ hi hj'
  have hm := short_linked W φ d q m p h hv ha r hp
  have hd : Ladder r l w := ⟨hp.hn,hw,hj'.1,hj'.2.1,hj'.2.2⟩
  let y := m.shortObservation W φ d q p h hv ha r hp hw hi
  let y' := m.shortObservation W φ d q p h hv ha r hp
    (mul_pos (Real.rpow_pos_of_pos (scale_pos j) _) hw) hj'
  exact h₀ hdom p.size.length hm y y' hd ((r.first k hi.1.le).trans hi.2.1)
    ht hw hu z hk hK (hh k hi)

end Critical.Shield.Method
