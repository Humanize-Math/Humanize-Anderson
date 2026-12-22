import Critical.ShortAnchorFourth

/-! Reduction to the single, leading-order cumulant estimate at the
observation radius. All lower-accuracy fourth-order estimates come
from the actual retained hierarchy. -/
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


def CubicChecks (K ρ : ℝ) (z : Record.Box) (x : ℝ) : Prop :=
  ∀ k, r.Holds (Real.exp x) k →
    ∃ c : ℝ, ρ/scale j ≤ c ∧ c ≤ K/scale j ∧
      Force.cost 0 x (Ordered.remainder (supply P)
        (courseField (shortCourse W φ d q m p h r) k x) x z c) ≤ K * scale j ^ (-(17/8:ℝ))

variable {W φ d q m} {rates : Contact.Rates} {e : TailRange} {J A H : ℝ}

theorem SurveyRange.cubic_masses
    (hu : SurveyRange W φ m L B J (Half.Domain W φ m L B J A) rates e)
    (ht : SurveyBounds W φ m (L+1) B (Half.Domain W φ m L B J A) H)
    (hd : d.s.β ≤ 10*q.δ) (hb : 0 < B) (hm : m.Profiles)
    {t : ℝ} (hd' : d.s.β < t) :
    ∀ᶠ j in atTop, ∀ (p : Record.Point (scale j) L)
      (h : Available W φ d q m p B) (hv : RecordValid d q p)
      (ha : RecordBound W φ d q m p B)
      (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
      (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
      Half.Domain W φ m L B J A (shortCourse W φ d q m p h r) →
      ∀ {K ρ : ℝ}, 1 ≤ K →
      ∀ (z : Record.Box) (h₁ : Real.exp (-t*scale j) ≤ 1),
      m.CubicChecks W φ d q p h r K ρ z (-t*scale j) →
      m.MassChecks W φ d q p h hv ha r hp K ρ z (Real.exp_pos _) h₁ := by
  filter_upwards [scale_tendsto.eventually (hu.fourth ht hb hm hd')] with j hn
  intro p h hv ha r hp hdom K ρ hK z h₁ h₀ k hi
  obtain ⟨c,hc,hu',h₃⟩ := h₀ k hi
  let a := shortCourse W φ d q m p h r
  let x := -t*scale j
  have he₀ : a.i.length = scale j := p.size.length
  have h₄ := hn a he₀ he₀ hdom (hdom.admissible he₀ hd) k hi.1 hi.2.1 hi.2.2
  let y := m.shortObservation W φ d q p h hv ha r hp (Real.exp_pos x) hi
  have hs (ω) : (y.random (Real.exp_pos x) h₁ z).V ω =
      (((Real.exp x)^2:ℝ):ℂ) • courseField a k x ω := by
    have hy := short_field W φ d q m p h hv ha r hp (Real.exp_pos x) h₁ hi z ω
    rw [Real.log_exp] at hy
    exact hy
  have hr := experiment_real W φ d q m p h hv ha r hp _ y
  refine ⟨⟨c,hc,hu',?_,?_⟩⟩
  · rw [Ordered.third_cost y _ _ _ hr rfl hs]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Real.exp x ^ 8)).trans_eq (by ring)
  · rw [Ordered.fourth_cost y _ _ _ hr rfl hs]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ Real.exp x ^ 12)).trans ?_
    have hj := scale_pos j
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hK

end Critical.Shield.Method
