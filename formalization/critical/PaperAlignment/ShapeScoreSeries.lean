import PaperAlignment.ShapeScoreReading
import PaperAlignment.ShapeMasksCells
import PaperAlignment.ShapeAlarmMode

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segSeries : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace VaryChosen
variable {F : ℕ → ℝ → Probes}
    (hχ : OnSegment χ φ ψ)
    (h : ∀ i, VaryChosen W (χ i) m L B K T e i (F i) (v i))
include h hχ

theorem charge (hL : 0 ≤ L+1) (hB : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    {ρ : ℕ → ℕ} (ht : StrictMono ρ) (M : ℝ)
    (t : Timing (v ∘ ρ)) {c : ℝ} (hc : c ∈ Icc (0:ℝ) K)
    (hz : Tendsto (fun n => Mark.zeroMode (v (ρ n)) 0) atTop (𝓝 c))
    (hm : (∀ n, (v (ρ n)).site.microscopic) ∨ ∀ n, ¬ (v (ρ n)).site.microscopic) :
    let w := v ∘ ρ
    ∃ b : Faults w M, ∀ σ z, StrictMono σ → b.Skips σ z →
      Nonempty (Spot.VaryReadings (χ := χ ∘ ρ ∘ σ) (variableSeries (v := w) (χ := χ ∘ ρ) (fun n => (h (ρ n)).origin) σ z) K) := by
  intro w
  have hn : Tendsto (length w) atTop atTop := (grows h).comp ht.tendsto_atTop
  have hp : PointEstimates w e.f (min e.z 1) e.c :=
    fun C hC => ht.tendsto_atTop.eventually (points h C hC)
  have ho n : (w n).p.Origin W (χ (ρ n)) (L+1) B := (h (ρ n)).origin
  have hz₁ := lt_min e.top zero_lt_one
  have hu := min_le_right e.z 1
  have hu' := Mark.vary_from_zeroMode pr mv (hχ.sub ρ) ho hn hz₁ hu e.rate e.strength hp t hz
  have hy : Faint w := Faint.sub (faint h mv) ht
  have ha := varying_readings pr hL hB (hχ.sub ρ) ho hn mv hz₁ hu e.rate e.strength hp M
    (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by norm_num)
  rcases hm with hm|hm
  · refine ha (fun n => Base.micro (hm n))
      (fun _ => .of_forall fun _ => Nat.zero_le _) ?_ t hu' hc.1 hc.2 hy
    intro U hU
    obtain ⟨C,N,hC,hc⟩ := Mark.segment_fine W φ ψ m pr hL hB zero_le_one hU
    refine ⟨C,hC,?_⟩
    filter_upwards [hn.eventually_ge_atTop N] with n hl
    obtain ⟨_,h₀,h₁,h₂⟩ := (h (ρ n)).start
    obtain ⟨t₀,ht₀,heq⟩ := hχ (ρ n)
    rw [heq] at h₀
    exact hc ht₀ h₀ hl h₁ h₂ (hm n)
  · let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (hm n))
    refine ha (fun n => Base.grain (step n)) (grain_before step hn t) ?_ t hu' hc.1 hc.2 hy
    intro U hU
    obtain ⟨C,N,hC,hc⟩ := Mark.segment_coarse W φ ψ m pr hL hB hU
    refine ⟨C,hC,?_⟩
    filter_upwards [hn.eventually_ge_atTop N] with n hl
    obtain ⟨t₀,ht₀,heq⟩ := hχ (ρ n)
    have he := ho n
    rw [heq] at he
    exact hc ht₀ he hl (step n)

theorem sequence (hL : 0 ≤ L+1) (hB : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) :
    ∃ (ρ : ℕ → ℕ) (z : ℕ → Space Ω), StrictMono ρ ∧
      (∀ n, z n ∈ (varyingRow W (χ (ρ n)) m (L+1) B (v (ρ n)) (h (ρ n)).origin).failures (Shield.Frozen.margin m.H)) ∧
      Nonempty (Spot.VaryReadings (χ := χ ∘ ρ) (variableSeries (v := v) (χ := χ) (fun n => (h n).origin) ρ z) K) := by
  obtain ⟨γ,hγ,t,ht,hg⟩ := isCompact_Icc.tendsto_subseq (fun n => (v n).phase_mem)
  have hp := (one_div_pos.mpr (add_pos zero_lt_one q.setup.ratio)).trans_le hγ.1
  obtain ⟨c,hc,r,hr,he⟩ := isCompact_Icc.tendsto_subseq
    (fun n => show Mark.zeroMode (v (t n)) 0 ∈ Icc (0:ℝ) K from
      ⟨Mark.nonnegative (h (t n)).origin _,(h (t n)).mode⟩)
  obtain ⟨s,hs,hm⟩ : ∃ s : ℕ → ℕ, StrictMono s ∧
      ((∀ n, (v (t (r (s n)))).site.microscopic) ∨ ∀ n, ¬ (v (t (r (s n)))).site.microscopic) := by
    by_cases hm : ∃ᶠ n in atTop, (v (t (r n))).site.microscopic
    · obtain ⟨s,hs,hm⟩ := extraction_of_frequently_atTop hm
      exact ⟨s,hs,.inl hm⟩
    obtain ⟨s,hs,hm⟩ := extraction_of_frequently_atTop (not_frequently.mp hm).frequently
    exact ⟨s,hs,.inr hm⟩
  let ρ := t ∘ r ∘ s
  have hρ : StrictMono ρ := ht.comp (hr.comp hs)
  let a : Timing (v ∘ ρ) := ⟨γ,hp,hg.comp (hr.comp hs).tendsto_atTop,
    hj.comp hρ.tendsto_atTop⟩
  let M := |T|+1
  have hM : T+1 ≤ Alarm.rate M := by
    unfold M Alarm.rate
    linarith only [le_abs_self T,abs_nonneg T]
  obtain ⟨b,hb⟩ := charge hχ h hL hB pr mv hρ M a hc (he.comp hs.tendsto_atTop) hm
  obtain ⟨σ,z,hσ,hz,hh⟩ := avoid hM ((grows h).comp hρ.tendsto_atTop)
    (fun n => (varyingRow W (χ (ρ n)) m (L+1) B (v (ρ n)) (h (ρ n)).origin).failures (Shield.Frozen.margin m.H)) (fun n => (h (ρ n)).frequent) b
  exact ⟨ρ ∘ σ,z,hρ.comp hσ,hh,hb σ z hσ hz⟩

end VaryChosen
end Critical.Shield.Alarm.Selection
