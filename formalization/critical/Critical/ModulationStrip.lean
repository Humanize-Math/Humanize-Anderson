import Critical.ModulationFace
import Critical.BornTests

/-! Synchronized readings constructed on the two physical subarcs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance modStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ProjectedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (rates : Contact.Rates) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      ∀ hx : Depart s x J R (-β*L) u (s.sample x).r.k,
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        ∀ hz : Trajectory.Body.Safe β J (-t) (p.piece x j t),
        ∃ (v : Gauge W φ m B (-t)) (a : s.Projected x r.K N r.δ)
          (b : v.Projected (p.piece x j t) r.K N r.δ),
          Through (v.sample (p.piece x j t)) P (-β*L) R ∧
          a.Stopped (-β*L) ∧ 8 ≤ a.C ∧ 2*(|rates.L| *(2*Real.pi)^2) ≤ a.C ∧
          b.Stopped (-β*L) ∧ 8 ≤ b.C ∧ 2*(|rates.L| *(2*Real.pi)^2) ≤ b.C ∧
          a.Centered hx.valid ∧ b.Centered hz ∧ a.finish = b.finish ∧
          p.Observe x U r.K N r.δ r.c j t a.finalValue b.finalValue

theorem projected_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Alarm.Family m)
    (hb : 0 < B) (hj : 0 ≤ J) {tail : TailRange} (hc : PeelControl W φ q m 2 B J rates tail)
    (r : Rules) (hk : 1 ≤ r.K) (hd : r.δ ≤ 1/100)
    (hg : ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r)
    (hf : ∀ᶠ N in atTop, ProjectedTests W φ m B J R N r rates) :
    ∀ᶠ N in atTop, FrozenTests W φ m B J R N r := by
  filter_upwards [hg,hf,Gauge.Projected.centered_initial W φ m B J hj,
    Gauge.Projected.ready hc hb d,eventually_ge_atTop (2:ℝ)] with N hG hF h h₀ hN
  intro L hl hu p hp s x u hx U j h₁ t h₂ he hz
  obtain ⟨v,a,b,hv,ha,ha₁,ha₂,hb',hb₁,hb₂,h₃,h₄,hh,ho⟩ :=
    hF hl hu p hp s x u hx j h₁ t h₂ he hz
  obtain ⟨hn,hL⟩ := Trajectory.StripChain.sizes h₁ h₂
  have ha' := hG.inward s (hn.trans hL) hx.valid
  have hν := hG.inward v hn hz
  have hy : -β*L < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr q.beta)
    (by linarith only [hn,hL,hN])
  obtain ⟨e,he₁,he₂,he₃,he₄⟩ := a.initial
    (h₀ (hn.trans hL) hu hx.valid ha' hx.cap a ha ha₁ ha₂) hx.valid hN ha hy
    (h hx.valid a (hn.trans hL) hk r.power hd ha' hx.cap ha h₃)
  obtain ⟨f,hf₁,hf₂,hf₃,hf₄⟩ := b.initial
    (h₀ hn (hL.trans hu) hz hν hv b hb' hb₁ hb₂) hz hN hb' hy
    (h hz b hn hk r.power hd hν hv hb' h₄)
  exact ⟨e,f,he₁,hf₁,he₂,⟨v,hv,hf₂⟩,he₃.trans (hh.trans hf₃.symm),
    by rw [he₄,hf₄]; exact ho⟩

end Critical.Shield.Method.Vary
