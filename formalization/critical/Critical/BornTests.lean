import Critical.BornGauge

/-! The two readings now refer to the realized mesh at each end of
the strip. The gain supplies all the earlier mask bounds at both ends. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance bornTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def FrozenTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      ∀ hx : Depart s x J R (-β*L) u (s.sample x).r.k,
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        ∀ hz : Trajectory.Body.Safe β J (-t) (p.piece x j t),
        ∃ e f : TwoLoop.Endpoint,
          Trajectory.Body.AtPoint e L x ∧ Trajectory.Body.AtPoint f (-t) (p.piece x j t) ∧
          s.InitialAt hx.valid e r.K N r.δ (-β*L) ∧
          (∃ v : Gauge W φ m B (-t), Through (v.sample (p.piece x j t)) P (-β*L) R ∧
            v.InitialAt hz f r.K N r.δ (-β*L)) ∧
          e.run.time e.run.n = f.run.time f.run.n ∧
          p.Observe x U r.K N r.δ r.c j t (e.run.value e.run.n) (f.run.value f.run.n)


theorem frozen_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hj : 0 ≤ J)
    (r : Rules) (hk : 1 ≤ r.K) (hd : r.δ ≤ 1/100)
    (hg : ∀ᶠ N in atTop, Gain W φ m B J R A N r)
    (hf : ∀ᶠ N in atTop, FrozenTests W φ m B J R N r) :
    ∀ᶠ N in atTop, OperatorTests W φ m B J R N r := by
  filter_upwards [hg,hf,Gauge.initial_readings W φ m B J hj] with N hG hF h
  intro L hl hu p hp s x u hx U j h₁ t h₂ he hz
  obtain ⟨e,f,h₃,h₄,hs,⟨v,hv,ht⟩,hh,ho⟩ := hF hl hu p hp s x u hx j h₁ t h₂ he hz
  obtain ⟨hN,hL⟩ := Trajectory.StripChain.sizes h₁ h₂
  exact ⟨e,f,h₃,h₄,h s hx.valid (hN.trans hL) hk r.power hd
      (hG.inward s (hN.trans hL) hx.valid) hx.cap h₃ hs,
    h v hz hN hk r.power hd (hG.inward v hN hz) hv h₄ ht,hh,ho⟩

end Critical.Shield.Method.Vary
