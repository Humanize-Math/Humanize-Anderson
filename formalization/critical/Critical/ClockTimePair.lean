import Critical.ClockTimeActual

/-! Joint testing at one prescribed logarithmic radius. The test
contains only readings of physical fields on the two courses. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance clockTimePairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def FaceTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      ∀ _hx : Depart s x J R (-β*L) u (s.sample x).r.k,
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        ∀ _hz : Trajectory.Body.Safe β J (-t) (p.piece x j t),

        let z := p.piece x j t
        ∀ v : Gauge W φ m B (-t), Through (v.sample z) P (-β*L) R →
        ∀ i < (s.sample x).r.k, -N/100 ∈ (s.sample x).r.arc i →
        ∀ k < (v.sample z).r.k, -N/100 ∈ (v.sample z).r.arc k →
          p.Observe x U r.K N r.δ r.c j t
            (s.observedClock x i (-N/100)) (v.observedClock z k (-N/100))

theorem FaceTests.paired (h : FaceTests W φ m B J R N r)
    (ht : TimedTrees W φ m B J R N r rates) (hN : 0 < N) :
    TreeTests W φ m B J R N r rates := by
  intro L hl hu p hp s x u hx U j hj t ha he hz
  obtain ⟨hn,hL⟩ := Trajectory.StripChain.sizes hj ha
  have hh := he.2 t ⟨ha.1,le_rfl⟩
  let z := p.piece x j t
  have ho : Zone W φ m B (2*J) R (-β*L) (-t) z := hh.2
  obtain ⟨v,hv⟩ := ho.2
  obtain ⟨a,hs,ta⟩ := ht s (hn.trans hL) hu le_rfl (by linarith only [hN,hn,hL])
    hx.valid hx.cap le_rfl (by linarith only [hN])
  obtain ⟨b,hb,tb⟩ := ht v hn (hL.trans hu) hL (by linarith only [hu,hn]) hz hv
    le_rfl (by linarith only [hN])
  refine ⟨v,a,b,hv,hs,hb,ta.trans tb.symm,?_⟩
  obtain ⟨i,hi,hi',ha'⟩ := a.actual hx.valid
  obtain ⟨k,hk,hk',hb'⟩ := b.actual hz
  rw [ta] at hi' ha'
  rw [tb] at hk' hb'
  rw [ha',hb']
  exact h hl hu p hp s x u hx j hj t ha he hz v hv i hi hi' k hk hk'

end Critical.Shield.Method.Vary
