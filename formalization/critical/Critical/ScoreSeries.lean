import Critical.ScorePick
import Critical.ScoreAvoid
import Critical.AlarmFluxMeanLimit

/-! Compactness and simultaneous earlier readings pass to a subsequence
of the recurrent failures. The countable exceptional sets have no
restrictions on the length at which their individual estimates begin. -/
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


private theorem sub_mark (X : ℕ → ℕ → ℝ) {u : ℝ} {ρ : ℕ → ℕ}
    (ht : Tendsto (fun p : ℕ × ℕ => (p.1,ρ p.2)) rareIteratedLimit rareIteratedLimit)
    (h : Tendsto (fun p : ℕ × ℕ => X p.1 p.2) rareIteratedLimit (𝓝 u)) :
    Tendsto (fun p : ℕ × ℕ => X p.1 (ρ p.2)) rareIteratedLimit (𝓝 u) := h.comp ht

private theorem sub_light (X : ℕ → ℕ → ℝ) {u : ℝ} {ρ : ℕ → ℕ}
    (ht : Tendsto (fun p : ℕ × ℕ => (p.1,ρ p.2)) rareIteratedLimit rareIteratedLimit)
    (h : ∀ᶠ p in rareIteratedLimit, X p.1 p.2 ≤ u) :
    ∀ᶠ p in rareIteratedLimit, X p.1 (ρ p.2) ≤ u := ht.eventually h

theorem tested_sub {a : ℕ → Spot W φ q L B} (h : Spot.Readings a K) :
    Spot.EarlierTests a K := by
  intro ρ hρ _
  have ht : Tendsto (fun p : ℕ × ℕ => (p.1,ρ p.2)) rareIteratedLimit rareIteratedLimit := by
    refine tendsto_def.2 fun s hs => ?_
    rw [← Filter.eventually_mem_set,Filter.eventually_curry_iff] at hs ⊢
    exact hs.mono fun _ he => hρ.tendsto_atTop.eventually he
  refine ⟨id,strictMono_id,?_⟩
  rw [Function.comp_id]
  refine ⟨⟨h.γ,h.delay,h.phase.comp hρ.tendsto_atTop,h.l,h.α,h.pos,
    h.c,h.nonnegative,h.upper,?_,?_⟩⟩
  · intro i
    exact sub_mark (fun j n => (a n).marks h.pos (h.l.probe i).asLp j) ht (h.marked i)
  · intro i ε hε
    exact sub_light (fun j n => (a n).observation h.pos (h.l.probe i).asLp j) ht (h.light i ε hε)

namespace Chosen
variable {F : ℕ → ℝ → Probes}
    (h : ∀ i, Chosen W φ m L B K T e i (F i) (v i))
include h

theorem charge (hL : 0 ≤ L+1) (hB : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    {ρ : ℕ → ℕ} (ht : StrictMono ρ) (M : ℝ)
    (t : Timing (v ∘ ρ)) {c : ℝ} (hc : c ∈ Icc (0:ℝ) K)
    (hz : Tendsto (fun n => Mark.zeroMode (v (ρ n)) 0) atTop (𝓝 c))
    (hm : (∀ n, (v (ρ n)).site.microscopic) ∨ ∀ n, ¬ (v (ρ n)).site.microscopic) :
    let w := v ∘ ρ
    ∃ b : Faults w M, ∀ σ z, StrictMono σ → b.Skips σ z →
      Nonempty (Spot.Readings (seriesAt (v := w) (fun n => (w n).allowed) σ z) K) := by
  intro w
  have hn : Tendsto (length w) atTop atTop := (grows h).comp ht.tendsto_atTop
  have hp : PointEstimates w e.f (min e.z 1) e.c :=
    fun C hC => ht.tendsto_atTop.eventually (points h C hC)
  have ho n : (w n).p.Origin W φ (L+1) B := (w n).allowed
  have hz₁ := lt_min e.top zero_lt_one
  have hu := min_le_right e.z 1
  have hu' := Mark.from_zeroMode pr mv ho hn hz₁ hu e.rate e.strength hp t hz
  have hy : Faint w := Faint.sub (faint h mv) ht
  have ha := readings pr hL hB ho hn mv hz₁ hu e.rate e.strength hp M
    (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by norm_num)
  rcases hm with hm|hm
  · refine ha (fun n => Base.micro (hm n))
      (fun _ => .of_forall fun _ => Nat.zero_le _) ?_ t hu' hc.1 hc.2 hy
    intro U hU
    obtain ⟨C,N,hC,hc⟩ := Mark.fine W φ m pr hL hB zero_le_one hU
    refine ⟨C,hC,?_⟩
    filter_upwards [hn.eventually_ge_atTop N] with n hl
    obtain ⟨_,h₀,h₁,h₂⟩ := (h (ρ n)).start
    exact hc h₀ hl h₁ h₂ (hm n)
  · let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (hm n))
    refine ha (fun n => Base.grain (step n)) (grain_before step hn t) ?_ t hu' hc.1 hc.2 hy
    intro U hU
    obtain ⟨C,N,hC,hc⟩ := Mark.coarse W φ m pr hL hB hU
    refine ⟨C,hC,?_⟩
    filter_upwards [hn.eventually_ge_atTop N] with n hl
    exact hc (ho n) hl (step n)

theorem sequence (hL : 0 ≤ L+1) (hB : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) :
    ∃ (ρ : ℕ → ℕ) (z : ℕ → Space Ω), StrictMono ρ ∧
      (∀ n, z n ∈ (row (v (ρ n))).failures (Shield.Frozen.margin m.H)) ∧
      Nonempty (Spot.Readings (seriesAt (v := v) (fun n => (v n).allowed) ρ z) K) := by
  obtain ⟨γ,hγ,t,ht,hg⟩ := isCompact_Icc.tendsto_subseq (fun n => (v n).phase_mem)
  have hp := (one_div_pos.mpr (add_pos zero_lt_one q.setup.ratio)).trans_le hγ.1
  obtain ⟨c,hc,r,hr,he⟩ := isCompact_Icc.tendsto_subseq
    (fun n => show Mark.zeroMode (v (t n)) 0 ∈ Icc (0:ℝ) K from
      ⟨Mark.nonnegative (v (t n)).allowed _,(h (t n)).mode⟩)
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
  obtain ⟨b,hb⟩ := charge h hL hB pr mv hρ M a hc (he.comp hs.tendsto_atTop) hm
  obtain ⟨σ,z,hσ,hz,hh⟩ := avoid hM ((grows h).comp hρ.tendsto_atTop)
    (fun n => (row (v (ρ n))).failures (Shield.Frozen.margin m.H)) (fun n => (h (ρ n)).frequent) b
  exact ⟨ρ ∘ σ,z,hρ.comp hσ,hh,hb σ z hσ hz⟩

end Chosen
end Critical.Shield.Alarm.Selection
