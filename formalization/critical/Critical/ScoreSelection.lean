import Critical.ScoreSeries

/-! Selection of one finite smooth score table at any prescribed
exponential rate. Failure of arbitrarily long tables would give a
single interlaced physical scheme and an expanding list of silent rays. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
   {r : Contact.Rates} {j : ℕ}


theorem exclude_chosen (hL : 0 ≤ L+1) (hB : 0 < B) (pr : m.Profiles)
    (mv : MovingProbes m) (hK : 1 ≤ K) (hδ : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1)
    {r : ℕ → ℕ} (hr : StrictMono r) (hc : 0 ≤ m.width.B) (d : Direct.List)
    (h : ∀ i, Chosen W φ m L B K T e i (bank hc d (r i)).tests (v i)) : False := by
  have he {ρ : ℕ → ℕ} (ht : StrictMono ρ) (z : ℕ → Space Ω)
      (hz : ∀ n, z n ∈ (row (v (ρ n))).failures (Shield.Frozen.margin m.H))
      (hp : Spot.EarlierTests (seriesAt (v := v) (fun n => (v n).allowed) ρ z) K) : False := by
    let A n := (row (v (ρ n))).spot (z n)
    have hl : Tendsto (fun n => (v (ρ n)).p.i.length) atTop atTop :=
      (Chosen.grows h).comp ht.tendsto_atTop
    refine Spot.escape (a := A) (d := d) (hb := hc) hK (Shield.Frozen.margin_pos m.pos).le hδ hl
      (fun n => (h (ρ n)).geometry.cube (z n))
      (fun n => ⟨le_rfl,(h (ρ n)).geometry.width (z n)⟩)
      (expanding_of_tests hc d ((hr.comp ht).tendsto_atTop) ?_) hp hz
    exact fun n => (h (ρ n)).indices (z n)
  classical
  by_cases hj : Tendsto (fun n => (v n).j) atTop atTop
  · obtain ⟨ρ,z,ht,hz,⟨b⟩⟩ := Chosen.sequence h hL hB pr mv hj
    exact he ht z hz (tested_sub b)
  rw [tendsto_atTop] at hj
  obtain ⟨k,hk⟩ := not_forall.mp hj
  obtain ⟨ρ,hρ,hu⟩ := extraction_of_frequently_atTop (not_eventually.mp hk)
  have hn (n : ℕ) : ((row (v n)).failures (Shield.Frozen.margin m.H)).Nonempty := by
    by_contra hb
    have hh := (Real.exp_pos _).trans (h n).frequent
    rw [Set.not_nonempty_iff_eq_empty.mp hb,measureReal_empty] at hh
    exact lt_irrefl _ hh
  choose z hz using hn
  apply he hρ (z ∘ ρ) (fun n => hz (ρ n))
  intro t _ ht
  obtain ⟨n,hn⟩ := (ht.eventually_ge_atTop k).exists
  exact (hu (t n) hn).elim

theorem finite_scores (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (T : ℝ)
    (hL : 0 ≤ L+1) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hK : 1 ≤ K) (hu : 1 < (β/6)^(1/4:ℝ)*K)
    (hδ : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1)
    (hc : 0 ≤ m.width.B) (d : Direct.List) :
    ∀ᶠ n in atTop, Screens W φ (method hc d n m) L B T := by
  by_contra hh
  obtain ⟨g,r,hr,hm,hp,he⟩ := repeated hc d hh
  let a := route m g
  obtain ⟨l,e,hc'⟩ := (SelectionBounds.stable_control W φ a L hL hp hm hB hT).exists
  obtain ⟨e',hp'⟩ := SelectionBounds.broad_control hc'
  have hn (i : ℕ) :
      ∃ b, Chosen W φ a L B K T e' i (bank hc d (r i)).tests b := by
    obtain ⟨_,_,hi⟩ := he i
    exact pick hp' hc' hB hp hm hu hi i
  choose v hv using hn
  exact exclude_chosen hL hB hp hm hK hδ hr hc d hv

end Critical.Shield.Alarm.Selection
