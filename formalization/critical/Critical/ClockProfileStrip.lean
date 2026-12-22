import Critical.ModulationStrip
import Critical.ClockProfileMounted

/-! The two physical tests on the strip need only the subarcs and their final comparison. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segmentStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def SegmentedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (rates : Contact.Rates) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      ∀ _hx : Depart s x J R (-β*L) u (s.sample x).r.k,
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        ∀ _hz : Trajectory.Body.Safe β J (-t) (p.piece x j t),
        ∃ (v : Gauge W φ m B (-t)) (a : s.Segmented x r.K N r.δ)
          (b : v.Segmented (p.piece x j t) r.K N r.δ),
          Through (v.sample (p.piece x j t)) P (-β*L) R ∧
          a.Aligned (-β*L) rates ∧ b.Aligned (-β*L) rates ∧ a.finish = b.finish ∧
          p.Observe x U r.K N r.δ r.c j t a.finalValue b.finalValue

open TwoLoop.Return

def ResidualWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ {K L R A δ y : ℝ} {s : Gauge W φ m B L} {x : State}
    (hx : Trajectory.Body.Safe β J L x) (p : s.Projected x K N δ),
    N ≤ L → L ≤ 2*N → 1 ≤ K → 0 < δ → δ ≤ 1/100 →
    Inward (s.sample x) P R A → Through (s.sample x) P y R → p.Stopped y →
    Window N (Real.exp (p.beginTime+L)) → (Real.exp (p.beginTime+L)^2)^2 ≤ N^(1/8:ℝ) →
    p.Residual hx

theorem segmented_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Alarm.Family m)
    (hb : 0 < B) {tail : TailRange} (hc : PeelControl W φ q m 2 B J rates tail)
    (r : Rules) (hk : 1 ≤ r.K) (hd : r.δ ≤ 1/100)
    (hg : ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r)
    (hres : ResidualWindow W φ m B J)
    (hf : ∀ᶠ N in atTop, SegmentedTests W φ m B J R N r rates) :
    ∀ᶠ N in atTop, ProjectedTests W φ m B J R N r rates := by
  filter_upwards [hg,hf,hres,Gauge.Segmented.project hc hb d,
    eventually_ge_atTop (2:ℝ)] with N hG hF h h₀ hN
  intro L hl hu p hp s x u hx U j h₁ t h₂ he hz
  obtain ⟨v,a,b,hv,ha,hb',hh,ho⟩ := hF hl hu p hp s x u hx j h₁ t h₂ he hz
  obtain ⟨hn,hL⟩ := Trajectory.StripChain.sizes h₁ h₂
  have ha' := hG.inward s (hn.trans hL) hx.valid
  have hν := hG.inward v hn hz
  obtain ⟨a',h₃,ha₀,ha₁,ha₂,hω,hwa,he₁,he₂⟩ := h₀ (hn.trans hL) hu hx.valid ha' hx.cap a ha
  obtain ⟨b',h₄,hb₀,hb₁,hb₂,hω',hwb,hf₁,hf₂⟩ := h₀ hn (hL.trans hu) hz hν hv b hb'
  obtain ⟨h₅,h₆⟩ := a'.windows hwa
  obtain ⟨h₇,h₈⟩ := b'.windows hwb
  have hr := h hx.valid a' (hn.trans hL) hu hk r.power hd ha' hx.cap ha₀ h₅ h₆
  have hs := h hz b' hn (hL.trans hu) hk r.power hd hν hv hb₀ h₇ h₈
  have hd' := hd.trans (by norm_num : (1:ℝ)/100 ≤ 1)
  exact ⟨v,a',b',hv,ha₀,ha₁,ha₂,hb₀,hb₁,hb₂,
    a'.centered_of_residual h₃ hx.valid hN (hn.trans hL) hu ha₁ hω hd' hr,
    b'.centered_of_residual h₄ hz hN hn (hL.trans hu) hb₁ hω' hd' hs,
    he₁.trans (hh.trans hf₁.symm),by rw [he₂,hf₂]; exact ho⟩

end Critical.Shield.Method.Vary
