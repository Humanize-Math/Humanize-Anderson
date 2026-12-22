import Critical.ShortProbeSurvey
import Critical.ShortProbeCore
import Critical.ShortRunPass

/-! Any true sampled path covered by the half-clock survey can use
the reduced spatial tests at the two interior observation radii. -/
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


def CoreChecks (K ρ C : ℝ) (z : Record.Box) {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) : Prop :=
  ∀ k l, k ≤ l → ∀ (hk : r.Holds w k) (hl : r.Holds ((scale j)^(1/50:ℝ)*w) l),
    Nonempty ((m.shortObservation W φ d q p h hv ha r hp hw hk).CoreTests
      (m.shortObservation W φ d q p h hv ha r hp
        (mul_pos (Real.rpow_pos_of_pos (scale_pos j) _) hw) hl) hw h₁ z K ρ C)


variable {W φ d q m} {rates : Contact.Rates} {e : TailRange} {J A H : ℝ}

theorem SurveyRange.reduce_short
    (hu : SurveyRange W φ m L B J (Half.Domain W φ m L B J A) rates e)
    (ht : SurveyBounds W φ m (L+1) B (Half.Domain W φ m L B J A) H)
    (hd : d.s.β ≤ 10*q.δ) :
    ∃ K₀ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ j in atTop, ∀ (p : Record.Point (scale j) L)
      (h : Available W φ d q m p B) (hv : RecordValid d q p)
      (ha : RecordBound W φ d q m p B)
      (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
      (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
      Half.Domain W φ m L B J A (shortCourse W φ d q m p h r) →
      ∀ {K ρ C x : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hc : 0 < C), K₀ ≤ K → C ≤ c₀ →
      2*Real.exp x ≤ 1 → 4*Real.pi*Real.exp x ≤ 1 →
      ∀ (z : Record.Box) (h₁ : Real.exp x ≤ 1),
      m.CoreChecks W φ d q p h hv ha r hp K ρ C z (Real.exp_pos x) h₁ →
      m.ShortChecks W φ d q p h hv ha r hp (coreScale hK hρ hc) z (Real.exp_pos x) h₁ := by
  obtain ⟨K₀,c₀,hc₀,hr⟩ := hu.probe_tests ht hd
  refine ⟨K₀,c₀,hc₀,?_⟩
  filter_upwards [scale_tendsto.eventually (hr 13)] with j hn
  intro p h hv ha r hp hdom K ρ C x hK hρ hc hk hC h₂ hπ z h₁ h₀ k l hkl hi hj
  obtain ⟨b⟩ := h₀ k l hkl hi hj
  let a := shortCourse W φ d q m p h r
  have he : a.i.length = scale j := p.size.length
  have hx : x ∈ a.r.arc k := by
    have hy := short_log d q p r (Real.exp_pos x) hi
    rw [Real.log_exp] at hy
    exact hy
  let y := m.shortObservation W φ d q p h hv ha r hp (Real.exp_pos x) hi
  have hs (ω) : (y.random (Real.exp_pos x) h₁ z).V ω =
      (((Real.exp x)^2:ℝ):ℂ) • courseField a k x ω := by
    have hy := short_field W φ d q m p h hv ha r hp (Real.exp_pos x) h₁ hi z ω
    rw [Real.log_exp] at hy
    exact hy
  obtain ⟨b'⟩ := hn (a := a) he he hdom hi.1 hx h₂ hπ y h₁ z hs hk hC
  exact b.box b' hK hρ hc

end Critical.Shield.Method
