import Critical.ClockCharacterTests

/-! The smooth test family implies the complete generator tests, including their interface conditions. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference


theorem PeelControl.smooth_sources (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        SmoothSources p → LocalSources p := by
  filter_upwards [h.switches (scope := scope) hb d]
    with N hj
  intro b hl hv C D K δ G r p hs hG hf
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have he (j) (h : j < r.k) := hj b hl hv r j h p.cube hs
    (by linarith only [hg])
  refine ⟨hf.1,?_,?_⟩
  · intro k
    obtain ⟨h₁,h₂,_⟩ := hf.2 k
    refine ⟨⟨h₁.start,fun j hj _ => (he j hj).pair k,h₁.flow⟩,?_⟩
    intro i m
    exact ⟨(h₂ i m).start,fun j hj _ => (he j hj).axis k i m,(h₂ i m).flow⟩
  · intro k
    have hh := (hf.2 k).2.2
    exact ⟨hh.start,fun j hj _ => (he j hj).cubic k,hh.flow⟩

end Critical.Shield.Method

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance smoothGeneratorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical


namespace SmoothData
variable (p : s.SmoothData x K N δ)

theorem generator (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ {K L R δ y : ℝ} {s : Gauge W φ m B L} {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
      Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R →
      ∀ p : s.SmoothData x K N δ, p.Aligned y rates J →
      ∃ u : s.GeneratorData x K N δ, u.Aligned y rates J ∧
        u.finish = p.finish ∧ u.finalValue = p.finalValue := by
  filter_upwards [h.smooth_sources (scope := fun _ => True) hb d,
    eventually_ge_atTop (1024:ℝ)] with N hp hN
  intro K L R δ y s x hl _hu hx hi ht p ha
  obtain ⟨v,he,r,C,D,g,hf,hω,h₁,h₂⟩ := p
  obtain ⟨hy,hcap,hc,hk⟩ := ha
  have hh : v.p.i.length = L := by rw [he,s.at_length]
  have ha : AdmissibleRecord W φ q m 2 B J v.p := by rw [he]; exact s.valid hx
  have hv : ObservedRecord W φ q m 2 B J rates v.p v.j := by
    rw [← he] at hi ht
    have h₀ : withinCap v.p P (rates.height φ β J*v.p.i.variance) (v.j+1) := by
      intro k h₁ t h₂
      have hh := ht k (h₁.le.trans v.inside) t h₂
        (h₂.2.trans ((v.p.r.logPoint_mono h₁).trans hy))
      exact hh.trans_lt (mul_lt_mul_of_pos_right
        (by linarith only [hi.gap,hi.large] : 5*R < rates.height φ β J) v.p.i.variance_pos)
    exact ⟨ha,hi.reliable.2 _ v.inside.le (fun k h₁ => h₀ k (Nat.lt_succ_of_lt h₁)),h₀⟩
  have hg : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hN,hl]))))
  have hu' := hp v (hl.trans_eq hh.symm) hv g (Trajectory.Body.symm x) hg hf
  let p : s.GeneratorData x K N δ := ⟨v,he,r,C,D,g,hu',hω,h₁,h₂⟩
  exact ⟨p,⟨hy,hcap,hc,hk⟩,rfl,rfl⟩

end SmoothData
end Gauge
end Critical.Shield.Method.Vary

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance smoothGeneratorStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SmoothTests.generator (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Alarm.Family m)
    (hb : 0 < B) {tail : TailRange} (hc : PeelControl W φ q m 2 B J rates tail)
    (r : Rules)
    (hg : ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r)
    (hf : ∀ᶠ N in atTop, SmoothTests W φ m B J R N r rates) :
    ∀ᶠ N in atTop, GeneratorTests W φ m B J R N r rates := by
  filter_upwards [hg,hf,Gauge.SmoothData.generator hc hb d] with N hG hF h₀
  intro L hl hu p hp s x u hx U j h₁ t h₂ he hz
  obtain ⟨v,a,b,hv,ha,hb',hh,ho⟩ := hF hl hu p hp s x u hx j h₁ t h₂ he hz
  obtain ⟨hn,hL⟩ := Trajectory.StripChain.sizes h₁ h₂
  have ha' := hG.inward s (hn.trans hL) hx.valid
  have hν := hG.inward v hn hz
  obtain ⟨a',h₃,he₁,he₂⟩ := h₀ (hn.trans hL) hu hx.valid ha' hx.cap a ha
  obtain ⟨b',h₄,hf₁,hf₂⟩ := h₀ hn (hL.trans hu) hz hν hv b hb'
  exact ⟨v,a',b',hv,h₃,h₄,he₁.trans (hh.trans hf₁.symm),by rw [he₂,hf₂]; exact ho⟩

end Critical.Shield.Method.Vary
