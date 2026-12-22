import PaperAlignment.PrefixDrift
import Critical.AlarmMaskEvidence

/-! No microscopic or diverging-step hypothesis is needed to evaluate
the marked scalar at a completed observation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance paperOffMarkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
variable {x : ℝ}

theorem PeelControl.full_mark_drift (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    Tendsto (fun n => Mark.driftCost (v n)) atTop (𝓝 0) := by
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
  have hrw (n) : ObservedRecord W φ q m L B J rates (w n).p (w n).j := ha (σ (ρ n))
  have hj : Tendsto (fun n => (w n).j) atTop atTop :=
    steps_of_later (fun n => (hrw n).1.origin) hu hi
  obtain ⟨D,hD,τ,hτ,hd⟩ := isCompact_Icc.tendsto_subseq (fun n => (w n).phase_mem)
  have ht : Timing (w ∘ τ) :=
    ⟨D,(one_div_pos.mpr (add_pos zero_lt_one q.setup.ratio)).trans_le hD.1,
      hd,hj.comp hτ.tendsto_atTop⟩
  have hz := h.mark_drift hb d (w ∘ τ) (hu.comp hτ.tendsto_atTop) (fun n => hrw (τ n)) ht
  obtain ⟨n,hn⟩ := (hz.eventually (eventually_mem_set.mpr hs)).exists
  exact hout _ hn

theorem PeelControl.completed_mark_limit (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (hx : Tendsto (fun n => (v n).p.x) atTop (𝓝 x))
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M) :
    Tendsto (fun n => Mark.zeroMode (v n) 0) atTop (𝓝 (Mark.scalarJ x M)) := by
  exact Mark.scalar_limit (fun n => (ha n).1.origin) d.profiles d.moving hv (by positivity) hb
    (Boot.size_record hv (fun n => (ha n).1)) (h.full_mark_drift hb d hv ha) hx hm hp

end Critical.Shield.Method
