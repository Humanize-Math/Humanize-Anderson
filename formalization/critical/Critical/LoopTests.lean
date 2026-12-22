import Critical.RollingBatch
import Critical.LoopPair

/-! The finite-part proof applies simultaneously to every path
and every prefix, with one lower threshold on the strip constants. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def LowerTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      Depart s x J R (-β*L) u (s.sample x).r.k →
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        Trajectory.Body.Safe β J (-t) (p.piece x j t) → p.LowerPair φ r x U j t

theorem lower_tests (φ : UnitTorusMollifier) (hb : β ≤ 1) :
    ∃ K₀ : ℝ, ∀ᶠ N in atTop, ∀ r : Rules, K₀ ≤ r.K → r.δ ≤ 1/100 →
      LowerTests W φ m B J R N r → TwoPoint W φ m B J R N r := by
  obtain ⟨C,K₀,hc⟩ := Trajectory.finite_readings φ
  refine ⟨K₀,?_⟩
  filter_upwards [hc] with N hn
  intro r hk hd h L hl hu p hf s x u hx U j hj t ht hp hz
  have hh := h hl hu p hf s x u hx j hj t ht hp hz
  exact hh.paired (hn r.K hk r.δ ⟨r.power,hd⟩) hb hx.valid hz hj ht

end Critical.Shield.Method.Vary
