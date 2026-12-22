import PaperAlignment.ShapeScorePick
import PaperAlignment.ShapeScoreSeries

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segScreen : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}



open PointCut.Look (OnSegment)
open TwoLoop.Return.FinitePart (segment)
variable {χ : ℕ → UnitTorusMollifier} {ψ : UnitTorusMollifier} {κ : ℝ}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True)}

theorem vary_exclude_chosen (hχ : OnSegment χ φ ψ) (hL : 0 ≤ L+1) (hB : 0 < B) (pr : m.Profiles)
    (mv : MovingProbes m) (hK : 1 ≤ K) (hδ : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1)
    {r : ℕ → ℕ} (hr : StrictMono r) (hc : 0 ≤ m.width.B) (d : Direct.List)
    (h : ∀ i, VaryChosen W (χ i) m L B K T e i (bank hc d (r i)).tests (v i)) : False := by
  have he {ρ : ℕ → ℕ} (ht : StrictMono ρ) (z : ℕ → Space Ω)
      (hz : ∀ n, z n ∈ (varyingRow W (χ (ρ n)) m (L+1) B (v (ρ n)) (h (ρ n)).origin).failures (Shield.Frozen.margin m.H))
      (hp : Spot.VaryTests (χ := χ ∘ ρ) (variableSeries (v := v) (χ := χ) (fun n => (h n).origin) ρ z) K) : False := by
    let A n := (varyingRow W (χ (ρ n)) m (L+1) B (v (ρ n)) (h (ρ n)).origin).spot (z n)
    have hl : Tendsto (fun n => (v (ρ n)).p.i.length) atTop atTop :=
      (VaryChosen.grows h).comp ht.tendsto_atTop
    refine Spot.varying_escape (χ := χ ∘ ρ) (a := A) (d := d) (hb := hc) hK (Shield.Frozen.margin_pos m.pos).le hδ hl
      (fun n => (h (ρ n)).geometry.cube (z n))
      (fun n => ⟨le_rfl,(h (ρ n)).geometry.width (z n)⟩)
      (expanding_of_tests hc d ((hr.comp ht).tendsto_atTop) ?_) hp hz
    exact fun n => (h (ρ n)).indices (z n)
  classical
  by_cases hj : Tendsto (fun n => (v n).j) atTop atTop
  · obtain ⟨ρ,z,ht,hz,⟨b⟩⟩ := VaryChosen.sequence hχ h hL hB pr mv hj
    exact he ht z hz (vary_tested_sub b)
  rw [tendsto_atTop] at hj
  obtain ⟨k,hk⟩ := not_forall.mp hj
  obtain ⟨ρ,hρ,hu⟩ := extraction_of_frequently_atTop (not_eventually.mp hk)
  have hn (n : ℕ) : ((varyingRow W (χ n) m (L+1) B (v n) (h n).origin).failures (Shield.Frozen.margin m.H)).Nonempty := by
    by_contra hb
    have hh := (Real.exp_pos _).trans (h n).frequent
    rw [Set.not_nonempty_iff_eq_empty.mp hb,measureReal_empty] at hh
    exact lt_irrefl _ hh
  choose z hz using hn
  apply he hρ (z ∘ ρ) (fun n => hz (ρ n))
  intro t _ ht
  obtain ⟨n,hn⟩ := (ht.eventually_ge_atTop k).exists
  exact (hu (t n) hn).elim

theorem segment_finite_scores (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (T : ℝ)
    (hL : 0 ≤ L+1) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hK : 1 ≤ K) (hu : 1 < (β/6)^(1/4:ℝ)*K)
    (hδ : K*(8*(10*q.setup.δ)*(2*Shield.Frozen.margin m.H+1)) < 1)
    (hc : 0 ≤ m.width.B) (d : Direct.List) :
    ∀ᶠ n in atTop, SegmentScreens W φ ψ (method hc d n m) L B T := by
  by_contra hh
  obtain ⟨g,r,hr,hm,hp,he⟩ := segment_repeated hc d hh
  let a := route m g
  obtain ⟨l,e,hc'⟩ := (MeanPath.stable_segment W φ ψ a L hL hp hm hB hT).exists
  obtain ⟨e',hp'⟩ := MeanPath.stable_prefix hc'
  have hn (i : ℕ) :
      ∃ t : ℝ, ∃ ht : t ∈ Icc (0:ℝ) 1, ∃ b,
        VaryChosen W (segment φ ψ t ht) a L B K T e' i (bank hc d (r i)).tests b := by
    obtain ⟨_,_,hi⟩ := he i
    exact vary_pick hp' hc' hB hp hm hu hi i
  choose t ht v hv using hn
  have hχ : OnSegment (fun n => segment φ ψ (t n) (ht n)) φ ψ :=
    fun n => ⟨t n,ht n,rfl⟩
  exact vary_exclude_chosen hχ hL hB hp hm hK hδ hr hc d hv

end Critical.Shield.Alarm.Selection
