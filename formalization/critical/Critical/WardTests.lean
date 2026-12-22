import Critical.WardReading
import Critical.LoopEstimate
import Critical.LoopBatch

/-! The two readings are taken on the product law, with the
zeroth copy as physical noise. Arbitrary correlations of all
operator remainders with that noise are allowed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance operatorTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def OperatorTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → L ≤ 2*N →
    ∀ p : StripChain State (-L) (-N), r.Follows p →
    ∀ (s : Gauge W φ m B L) (x : State) (u : ℝ),
      Depart s x J R (-β*L) u (s.sample x).r.k →
      let U := Kept W φ m B J R (-β*L) p x
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        Trajectory.Body.Safe β J (-t) (p.piece x j t) →
        ∃ e f : TwoLoop.Endpoint,
          Trajectory.Body.AtPoint e L x ∧ Trajectory.Body.AtPoint f (-t) (p.piece x j t) ∧
          Trajectory.OperatorReading φ (Seed.copy W 0) e x r.K N r.δ ∧
          Trajectory.OperatorReading φ (Seed.copy W 0) f (p.piece x j t) r.K N r.δ ∧
          e.run.time e.run.n = f.run.time f.run.n ∧
          p.Observe x U r.K N r.δ r.c j t (e.run.value e.run.n) (f.run.value f.run.n)

theorem operator_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) (hb : β ≤ 1) :
    ∃ K₀ : ℝ, ∀ r : Rules, K₀ ≤ r.K → r.δ ≤ 1/100 →
      (∀ᶠ N in atTop, OperatorTests W φ m B J R N r) →
      ∀ᶠ N in atTop, LowerTests W φ m B J R N r := by
  obtain ⟨K₀,h⟩ := Trajectory.original_estimate φ (Seed.copy W 0)
  refine ⟨max 1 K₀,?_⟩
  intro r hK hd ho
  obtain ⟨h₀,hk⟩ := max_le_iff.mp hK
  have ht := (tendsto_rpow_neg_atTop r.power).const_mul r.K
  rw [mul_zero] at ht
  filter_upwards [h,ho,ht.eventually (ge_mem_nhds zero_lt_one),
    Trajectory.operator_readings φ (Seed.copy W 0) J] with N h h' htime hv
  intro L hl hu p hf s x u hx U j hj t ht hp hz
  obtain ⟨e,f,he',hf',h₁,h₂,hh,ho'⟩ := h' hl hu p hf s x u hx j hj t ht hp hz
  obtain ⟨hs,hm⟩ := Trajectory.StripChain.sizes hj ht
  exact ⟨e,f,he',hf',h r.K hk r.δ ⟨r.power,hd⟩ htime (hs.trans hm) hb hx.valid he'
    (hv (hs.trans hm) hb hx.valid he' h₀ ⟨r.power,hd⟩ h₁),
    h r.K hk r.δ ⟨r.power,hd⟩ htime hs hb hz hf' (hv hs hb hz hf' h₀ ⟨r.power,hd⟩ h₂),hh,ho'⟩

end Critical.Shield.Method.Vary
