import PaperAlignment.PrefixScalar

/-! Identification of the marked mean at the observation and every
fixed earlier level from the physical stopped estimates. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmOffTimedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
variable {x : ℝ}

theorem PeelControl.mark_drift (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) : PrefixDrift W φ q m L B J rates := by
  intro v hv ha t
  obtain ⟨a,u⟩ := h.prefix
  have hh (ρ : ℕ → ℕ) (hr : StrictMono ρ) (b : ∀ n, Scan.Base (v (ρ n)))
      (hs : Tendsto (fun n => Mark.previousCost (v (ρ n)) (b n).p) atTop (𝓝 0)) :
      Tendsto (fun n => Mark.driftCost (v (ρ n))) atTop (𝓝 0) := by
    let w := v ∘ ρ
    have hu : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : ObservedRecord W φ q m L B J rates (w n).p (w n).j := ha (ρ n)
    exact Mark.reduce_cost d.profiles (fun n => (h₀ n).1.origin) hu
      (lt_min a.top zero_lt_one) (min_le_right _ _) a.rate a.strength (u.capped hu h₀) b hs
  rw [tendsto_def]
  intro s hs
  classical
  by_contra hf
  obtain ⟨σ,hσ,hout⟩ := extraction_of_frequently_atTop
    (not_eventually.mp (show ¬ ∀ᶠ n in atTop, Mark.driftCost (v n) ∈ s from hf))
  by_cases hm : ∃ᶠ n in atTop, (v (σ n)).site.microscopic
  · obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop hm
    have hz : Tendsto (fun n => Mark.driftCost (v (σ (ρ n)))) atTop (𝓝 0) := by
      apply hh _ (hσ.comp hr) (fun n => Scan.Base.micro (hi n))
      simp only [Scan.Base.micro,Mark.previousCost,Finset.range_zero,Finset.sum_empty]
      exact tendsto_const_nhds
    obtain ⟨n,hn⟩ := (hz.eventually (eventually_mem_set.mpr hs)).exists
    exact hout _ hn
  obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hm).frequently
  let w := v ∘ σ ∘ ρ
  have hu : Tendsto (length w) atTop atTop := hv.comp (hσ.comp hr).tendsto_atTop
  have h₀ (n) : ObservedRecord W φ q m L B J rates (w n).p (w n).j := ha (σ (ρ n))
  have ho (n) := (h₀ n).1.origin
  let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (hi n))
  obtain ⟨r⟩ := AdmissibleRecord.reference hu (fun n => (h₀ n).1)
  have hz := hh _ (hσ.comp hr) (fun n => Scan.Base.grain (step n))
    (Mark.prefix_limit (h.retained_anchors hb d hu h₀ step) r ho hu
      (h.mixed hb d w hu h₀ (restrictTiming t (hσ.comp hr)) step))
  obtain ⟨n,hn⟩ := (hz.eventually (eventually_mem_set.mpr hs)).exists
  exact hout _ hn

theorem PeelControl.mark_scalar (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (t : Timing v) (hx : Tendsto (fun n => (v n).p.x) atTop (𝓝 x))
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M) (j : ℕ) :
    Tendsto (fun n => Mark.zeroMode (v n) j) atTop (𝓝 (Mark.scalarJ x M)) := by
  have ho n := (ha n).1.origin
  obtain ⟨a,u⟩ := h.prefix
  have he := Mark.scalar_limit ho d.profiles d.moving hv (by positivity) hb
    (Boot.size_record hv (fun n => (ha n).1)) (h.mark_drift hb d v hv ha t) hx hm hp
  have hd := Mark.point_oscillation d.profiles d.moving ho hv (lt_min a.top zero_lt_one)
    (min_le_right _ _) a.rate a.strength (u.capped hv ha) j
  simpa only [sub_add_cancel,zero_add] using hd.add he

end Critical.Shield.Method

#print axioms Critical.Shield.Method.PeelControl.mark_scalar