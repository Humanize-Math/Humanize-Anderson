import Critical.TransitBorderClose

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Critical.Shield.Reset
namespace Border


theorem bigger (h : FaceRays W φ m B J R N Z C α r) (hc : C ≤ K) :
    FaceRays W φ m B J R N Z K α r := by
  intro L hl hu n hn hh
  obtain ⟨s,hs⟩ := h L hl hu n hn hh
  refine ⟨s,?_⟩
  intro w hw
  refine ⟨(hs w hw).1,fun f hf => ⟨((hs w hw).2 f hf).1,?_⟩⟩
  intro d hd t ht
  exact ((hs w hw).2 f hf).2 d hd t ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_lt ht)

/-- Fixed-grid tests suffice. The integral end of each slot uses the
left grid, including its initial heat time and its actual Bernoulli cells. -/
theorem reset_rays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), m.ReadyBasis φ (2+1) B →
    Trajectory.Chart.SeedRange φ (Seed.copy W 0) β 2 B →
    β ≤ 1/100000000 → β ≤ 10*q.δ →
    ∀ {R J : ℝ}, 40 ≤ R → (∀ᶠ N in atTop, IncomingFacts W φ m B J R N) →
    (∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Works J R) →
    ∀ {C α : ℝ} {r : Rules}, 10*α ≤ Critical.Budget.tau Critical.Budget.a →
    (∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), FaceRays W φ m B J R N Z C α r) →
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      LawRays W φ m B J R N Z C' α r := by
  filter_upwards [Gauge.exists_large (β := β) W φ,Gauge.supplied W φ,cells W φ] with
    B hg hs h q m hB hseed hb hd R J hr hin hw C α r ha hf
  have he : ∀ᶠ l in atTop, ∃ v : Gauge W φ m B l, v.Works J R := by
    filter_upwards [hg q m hd,hw] with l hl hh
    exact ⟨hl.some,hh _⟩
  have hi := integer hb hr he hin ((h m hB).mono
    (fun _ ht {M} g v x u hu hx => ht g v x u hu (J := J) hx))
  refine ⟨max C (Seed.View.D q), (zero_le_one.trans (Seed.View.one q)).trans
    (le_max_right _ _),law_rays hb (hs m hseed hB) hw (le_max_right _ _) ha hi ?_⟩
  filter_upwards [hf] with Z hZ N hN
  exact bigger (hZ N hN) (le_max_left _ _)

end Border
end Critical.Shield.Method.Vary
