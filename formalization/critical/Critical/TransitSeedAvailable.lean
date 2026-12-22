import Critical.TransitSeedSites

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSeedAvailableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem Gauge.supplied (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ B in atTop, ∀ {β : ℝ} {q : Plan β} (m : Method q.setup),
      Trajectory.Chart.SeedRange φ (Seed.copy W 0) β 2 B → m.ReadyBasis φ (2+1) B →
      ∀ᶠ L in atTop, ∀ s : Gauge W φ m B L, s.Supplied := by
  filter_upwards [early_averages W φ] with B he β q m hseed hb
  obtain ⟨N,hN⟩ := hseed q
  filter_upwards [he m (by norm_num : (0:ℝ) ≤ 2+1) hb,
    Record.eventual_parameters φ (Seed.copy W 0) 2 (show 0 < 2*β by linarith only [q.beta])
      (by norm_num [Critical.Budget.tau,Critical.Budget.a] :
        0 < Critical.Budget.tau Critical.Budget.a),eventually_ge_atTop N] with L h₁ h₂ h₃ s
  refine ⟨?_,fun x => h₂ _,?_⟩
  · intro x
    exact hN _ h₃ _ (s.start x).low (s.start x).high (record s.pos x).size.strength
  intro x p hp
  have hc : Record.Corridor p.i.length p.i := p.size.length.symm ▸ p.size
  exact h₁ p.i (s.start x).low (s.start x).high hc p.c
    (matrixCube_of_upper p.symm p.cube) (point_mass p.size.length p.mass) hp

def Sight (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N Z : ℝ) : Prop :=
  ∀ (L : ℝ), (4/3)*N ≤ L → L ≤ 2*N →
    ∀ (n : ℕ) (w : Input), Site W φ m B J R N L n w →
      ∃ s : Gauge W φ m B (-w.1), s.Viewed w.2.1 Z

theorem sight (hb : β ≤ 1/100000000)
    (hs : ∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Supplied)
    (hw : ∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Works J R) :
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), Sight W φ m B J R N Z := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hs.and hw)
  filter_upwards [Seed.View.charges q hb,eventually_ge_atTop T] with Z hz ht
  rintro N ⟨hl,hu⟩ L _ hL n w h
  obtain ⟨s,i,hi⟩ := h.gauge
  have h₀ := hl.trans h.bottom
  have h₁ := hT _ (ht.trans h₀)
  exact ⟨s,s.obtain_view (h₁.1 s) (hz _ ⟨h₀,by linarith only [h.top,hL,hu]⟩)
    (h₁.2 s) hi (by linarith only [h.bottom,hL])⟩

end Critical.Shield.Method.Vary
