import Critical.ShortAnchorMasses
import Critical.SpatialAnchors
import Critical.ShortRunShift
import Critical.ShortProbeSurvey

/-! Reduction on actual records via the physical shift of the random tape
and the tenth-moment bounds at the first heat radius. -/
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


def MassChecks (K ρ : ℝ) (z : Record.Box) {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) : Prop :=
  ∀ k, ∀ hk : r.Holds w k,
    Nonempty ((m.shortObservation W φ d q p h hv ha r hp hw hk).Masses hw h₁ z K ρ)

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {W φ d q m} {rates : Contact.Rates} {e : TailRange} {J A H : ℝ}

theorem SurveyRange.anchor_masses (hm : MovingProbes m)
    (hu : SurveyRange W φ m L B J (Half.Domain W φ m L B J A) rates e)
    (ht : SurveyBounds W φ m (L+1) B (Half.Domain W φ m L B J A) H)
    (hd : d.s.β ≤ 10*q.δ) :
    ∃ C : ℝ → ℝ, ∀ᶠ j in atTop, ∀ (p : Record.Point (scale j) L)
      (h : Available W φ d q m p B) (hv : RecordValid d q p)
      (ha : RecordBound W φ d q m p B)
      (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
      (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
      Half.Domain W φ m L B J A (shortCourse W φ d q m p h r) →
      ∀ {K ρ x : ℝ}, 0 ≤ K → 0 < ρ →
      2*Real.exp x ≤ 1 → 4*Real.pi*Real.exp x ≤ 1 →
      ∀ (z : Record.Box) (h₁ : Real.exp x ≤ 1),
      m.MassChecks W φ d q p h hv ha r hp K ρ z (Real.exp_pos x) h₁ →
      m.AnchorChecks W φ d q p h hv ha r hp (C K) ρ z (Real.exp_pos x) h₁ := by
  obtain ⟨K₀,c₀,_,hr⟩ := hu.probe_tests ht hd
  obtain ⟨D,hD,he⟩ := edge_envelope
  refine ⟨fun K => allocation D K (max 0 K₀),?_⟩
  filter_upwards [scale_tendsto.eventually (hr 13)] with j hn
  intro p h hv ha r hp hdom K ρ x hK hρ h₂ hπ z h₁ h₀ k hi
  obtain ⟨b⟩ := h₀ k hi
  let a := shortCourse W φ d q m p h r
  have he₀ : a.i.length = scale j := p.size.length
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
  obtain ⟨b'⟩ := hn (a := a) he₀ he₀ hdom hi.1 hx h₂ hπ y h₁ z hs (le_max_right 0 K₀) (le_refl c₀)
  exact ⟨b.anchors b'.tenth (experiment_shift W φ d q m p h hv ha r hp hm) hρ.le hK
    (le_max_left 0 K₀) hD he⟩

end Critical.Shield.Method


