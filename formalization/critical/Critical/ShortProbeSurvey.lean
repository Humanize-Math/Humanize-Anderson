import Critical.ShortProbeArc
import Critical.AlarmHalfSamples
import Critical.JointPeelControl

/-! The half-clock survey supplies the small-point estimate on every
physical record. Its trust estimate allows use at every interior scale. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source



open ShortTest ShortAt

theorem Half.Domain.admissible {A : ℝ} (u : Half.Domain W φ m L B J A a)
    (he : a.i.length = a.N) (hd : β ≤ 10*q.δ) : AdmissibleRecord W φ q m L B J a := by
  obtain ⟨_,M,N,p,r,h,ht,hp,hc,hx,hG,rfl⟩ := u
  have hh : M = N := p.size.length.symm.trans he
  subst N
  exact ⟨M,p,r,h,ht,hp,hd,hc,by linarith only [hx,q.beta],hG,rfl⟩

theorem SurveyRange.probe_tests {A H : ℝ}
    (hu : SurveyRange W φ m L B J (Half.Domain W φ m L B J A) rates e)
    (ht : SurveyBounds W φ m (L+1) B (Half.Domain W φ m L B J A) H)
    (hd₀ : β ≤ 10*q.δ) :
    ∃ K₀ c₀ : ℝ, 0 < c₀ ∧ ∀ p : ℕ, ∀ᶠ N in atTop,
    ∀ {a : Course (Space Ω) m}, a.i.length = N → a.i.length = a.N →
    Half.Domain W φ m L B J A a →
    ∀ {j}, j < a.r.k → ∀ {x}, x ∈ a.r.arc j → 2*Real.exp x ≤ 1 →
    4*Real.pi*Real.exp x ≤ 1 → ∀ {D ξ f : ℝ}
    {r : Record.Band φ (Seed.copy W 0) N D ξ f} (y : ShortAt r (Real.exp x))
    (h₁ : Real.exp x ≤ 1) (z : Record.Box),
    (∀ ω, (y.random (Real.exp_pos _) h₁ z).V ω =
      (((Real.exp x)^2:ℝ):ℂ) • courseField a j x ω) →
    ∀ {K c : ℝ}, K₀ ≤ K → c ≤ c₀ → Nonempty (y.ProbeTests (Real.exp_pos _) h₁ z K c p) := by
  obtain ⟨A,b,hA,hb,h⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨D,d,hD,hd,h'⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE e.strength e.rate
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K₀,c₀,hc₀,hr⟩ := Probe.bundle hA hb e.strength (half_pos e.rate) hz
  obtain ⟨T,ht'⟩ := ht.trust
  refine ⟨K₀,c₀,hc₀,?_⟩
  intro p
  filter_upwards [h,h',hg,hu.estimates K hK,eventually_ge_atTop T,hr p]
    with N hm hm' hn he₀ hT hr
  intro a ha he' u j hj x hx h₂ hπ D ξ f r y h₁' z hy
  have he := u.admissible he' hd₀
  have hp := (he₀ a ha u j hj (fun i hi => ht' a u (hT.trans_eq ha.symm) i (hi.trans hj))
    x hx).2
  obtain ⟨hu,hv,hk⟩ := hm ha he hj.le hx
  have h₀ := hk (Force.peeling x) (by unfold radiusTime; ring)
  have h₁ := (hm' ha he hj.le hx).2.2 (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
  have hw := Real.exp_pos x
  have hmo (z : Space Ω) := hs x hu hd _ (h₁ z)
  rw [PeelPoints,ha] at hp
  have hwindow := hn hw hu (Force.peeling x) (min_le_right e.z 1) h₀ hmo
    (μ := supply P) (fun z hz => hp z ⟨hz.1,
      hz.2.trans (min_le_left _ _)⟩)
  intro K' c'
  exact hr hw h₁' h₂ hπ y z _ hv hy h₀ hwindow

end Critical.Shield.Method
