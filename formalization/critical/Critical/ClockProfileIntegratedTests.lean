import Critical.ClockProfileIntegrated

/-! A finite strip with only the connected zero and kinetic covariance tests and cubic projection. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance integratedStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Reset (IncomingFacts)

def IntegratedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (rates : Contact.Rates) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      ∀ _hx : Depart s x J R (-β*L) u (s.sample x).r.k,
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        ∀ _hz : Trajectory.Body.Safe β J (-t) (p.piece x j t),
        ∃ (v : Gauge W φ m B (-t)) (a : s.Integrated x r.K N r.δ)
          (b : v.Integrated (p.piece x j t) r.K N r.δ),
          Through (v.sample (p.piece x j t)) P (-β*L) R ∧
          a.Aligned (-β*L) rates J ∧ b.Aligned (-β*L) rates J ∧ a.finish = b.finish ∧
          p.Observe x U r.K N r.δ r.c j t a.finalValue b.finalValue

theorem integrated_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Alarm.Family m)
    (hb : 0 < B) {tail : TailRange} (hc : PeelControl W φ q m 2 B J rates tail)
    (r : Rules)
    (hg : ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r)
    (hf : ∀ᶠ N in atTop, IntegratedTests W φ m B J R N r rates) :
    ∀ᶠ N in atTop, TrimmedTests W φ m B J R N r rates := by
  filter_upwards [hg,hf,Gauge.Integrated.certify hc hb d] with N hG hF h₀
  intro L hl hu p hp s x u hx U j h₁ t h₂ he hz
  obtain ⟨v,a,b,hv,ha,hb',hh,ho⟩ := hF hl hu p hp s x u hx j h₁ t h₂ he hz
  obtain ⟨hn,hL⟩ := Trajectory.StripChain.sizes h₁ h₂
  have ha' := hG.inward s (hn.trans hL) hx.valid
  have hν := hG.inward v hn hz
  obtain ⟨a',h₃,he₁,he₂⟩ := h₀ (hn.trans hL) hu hx.valid ha' hx.cap a ha
  obtain ⟨b',h₄,hf₁,hf₂⟩ := h₀ hn (hL.trans hu) hz hν hv b hb'
  exact ⟨v,a',b',hv,h₃,h₄,he₁.trans (hh.trans hf₁.symm),by rw [he₂,hf₂]; exact ho⟩

end Critical.Shield.Method.Vary
