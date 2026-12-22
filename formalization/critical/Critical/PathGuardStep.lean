import Critical.PathGuardRange

/-! The neighboring finite-part clock, including the kinetic correction,
pays both tolerances at a returning point. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u β B C δ x : ℝ} {q : Chart} {s : Seed.Plan β} {m : Method s.setup}
  {i : Cutoff} {j : ℕ}

open TwoLoop

theorem guarded_motion (q : Chart) (u : ℝ) {K c : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hu : δ < 1/4) (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ (x : ℝ) (l : ℕ),
      j ≤ l → l < i.last → q.Guard i x (l+1) → q.Adjacent i x l K δ c → q.Guard i x l := by
  obtain ⟨A,_,ha⟩ := q.anchored_constants (u := u)
  let D := max K (max A (12*(1+4*K^2)))
  have hk : K ≤ D := le_max_left _ _
  have hw : 12*(1+4*K^2) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have he : A ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have ht := scale_tendsto.eventually
    ((RangeOK.eventually hK hk hδ hu).and (SwitchOK.eventually hK hδ hu hc))
  have hp := zero_lt_one.trans_le ((hK.trans hk).trans (Endpoint.charge_ge (hK.trans hk)))
  have hD : 0 < 4*Endpoint.charge D := by positivity
  obtain ⟨k,hh⟩ := eventually_atTop.mp (ht.and ((afford hD hδ).and (afford_matrix hD)))
  filter_upwards [eventually_ge_atTop k] with j hj
  filter_upwards [ha] with i hi x l hl hli hg had
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hh l (hj.trans hl)
  have hb : q.PhysicalBounds i x l A := hi x l hli
  obtain ⟨a,b⟩ := had.step hli hK hk hw hδ hu h₁ h₂ (hb.mono he)
  exact hg.previous hli hD h₃ h₄ a b

variable {b : Directions} {r : Contact.Rates}

theorem guarded_return (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) {K c : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hu : δ < 1/4) (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ (x : ℝ) (l : ℕ),
      j ≤ l → l < i.last → q.Guard i x (l+1) →
      ∀ {N L J C : ℝ} {p : Record.Point N L} {b : Directions},
      Method.Survey.NoExit W φ s m r B J p
        (q.ReturnData φ W b i x l C ∧ q.Adjacent i x l K δ c) →
      Method.Survey.NoExit W φ s m r B J p (q.guarded.ReturnData φ W b i x l C) := by
  filter_upwards [q.guarded_motion u hK hδ hu hc] with j hj
  filter_upwards [hj] with i hi x l hl hli hg
  rintro N L J C p b ⟨g,hg'⟩
  refine ⟨g,?_⟩
  intro h hs hp hd
  dsimp only
  intro a₁ a₂
  obtain ⟨⟨hv,ht,hr⟩,ha⟩ := hg' h hs hp hd a₁ a₂
  exact ⟨⟨hv,hi x l hl hli hg ha⟩,ht,hr⟩

end Critical.Trajectory.Chart
