import Critical.ScoreLight

/-! Simultaneous selection of ordinary and marked observations.
The only exclusions are those actually paid for on the same visits. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000
open ProbabilityTheory Method OffBall.Source Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ} {a : ∀ n, Scan.Base (v n)}


open Scan
set_option maxRecDepth 3100

def seriesAt (ho : ∀ n, (v n).p.Origin W φ L B)
    (ρ : ℕ → ℕ) (z : ℕ → Space Ω) : ℕ → Spot W φ q L B :=
  fun i => ⟨m,_,v (ρ i),ho (ρ i),z i⟩

theorem light_faults (hor : ∀ n, (v n).p.Origin W φ L B)
    (hlen : Tendsto (length v) atTop atTop) (hf : Faint v)
    (t : Timing v) (ha : 0 < α) (hα : 1/8 ≤ α) (d : Direct.List)
    {D : ℝ} (h : ∀ i j, i ≤ j → ∀ k : RareWeakPDETest,
      Paid v M (fun n => Scan.offset ha (a n) i j k.asLp k.asLp)
        (fun n => Mark.cost D ((v n).relative j) k)) :
    ∃ b : Faults v M, ∀ ρ z, StrictMono ρ → b.Skips ρ z → ∀ i,
      Light (v ∘ ρ) ha (d.probe i) z := by
  let X (u : ℕ × ℕ × ℕ) (n : ℕ) := Scan.offset ha (a n) u.1 u.2.1
    (d.probe u.2.2).asLp (d.probe u.2.2).asLp
  let C (u : ℕ × ℕ × ℕ) n := Mark.cost D ((v n).relative u.2.1) (d.probe u.2.2)
  have he (u : ℕ × ℕ × ℕ) (hu : u.1 ≤ u.2.1) : Paid v M (X u) (C u) :=
    h u.1 u.2.1 hu (d.probe u.2.2)
  obtain ⟨b,hb⟩ := Faults.collect he
  refine ⟨b,?_⟩
  intro ρ z hρ hz i
  have ht : Timing (v ∘ ρ) := ⟨t.delay,t.positive,t.phase.comp hρ.tendsto_atTop,
    t.steps.comp hρ.tendsto_atTop⟩
  exact light (a := fun n => a (ρ n)) (D := D) (fun n => hor (ρ n)) (hlen.comp hρ.tendsto_atTop)
    (hf.sub hρ) ht ha hα _ (fun j k hjk => hb ρ z hρ hz (j,k,i) hjk)

private theorem marks_faults {K : ℝ} (b : Marks v M K) :
    ∃ d : Faults v M, ∀ ρ z, StrictMono ρ → d.Skips ρ z → ∀ i, Tendsto (fun p : ℕ × ℕ => (v (ρ p.2)).markedAt (p.1+1) b.pos (b.probes.probe i).asLp (z p.2))
      rareIteratedLimit (𝓝 (b.c*‖(b.probes.probe i).asLp‖^2)) := by
  choose E hE he using b.tests
  choose N hN using fun i => eventually_atTop.mp (he i)
  let Y (u : ℕ × ℕ) n (ω : Space Ω) :=
    (v n).markedAt (u.2+1) b.pos (b.probes.probe u.1).asLp ω -
      b.c*‖(b.probes.probe u.1).asLp‖^2
  have hh (u : ℕ × ℕ) (hu : N u.1 ≤ u.2) : Paid v M (Y u) (fun _ => E u.1 u.2) :=
    hN _ _ hu
  obtain ⟨d,hd⟩ := Faults.collect hh
  refine ⟨d,fun ρ z ht hz i => rareIteratedLimit_tendsto_iff.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop (N i),
    (hE i).eventually (gt_mem_nhds (half_pos hε))] with j hj hh
  obtain ⟨f,hf,hb⟩ := hd ρ z ht hz (i,j) hj
  filter_upwards [hb,hf.eventually (gt_mem_nhds (half_pos hε))] with n hn hm
  rw [dist_eq_norm]
  exact hn.trans_lt (by linarith only [hh,hm])

theorem readings (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (ha : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (a : ∀ n, Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j)
    (hw : Mark.Available v a) (t : Timing v) {u K : ℝ} (hm : Mark.Average v ha u)
    (hu' : 0 ≤ u) (hu'' : u ≤ K) (hy : Faint v) :
    ∃ b : Faults v M, ∀ ρ z, StrictMono ρ → b.Skips ρ z →
      Nonempty (Spot.Readings (seriesAt hor ρ z) K) := by
  obtain ⟨_,_,hh⟩ := Mark.centered h hl hb hor hlen hmv hz₁ hu hc hf hp M ha h₁ h₂ a hstart hw
  obtain ⟨_,_,hs⟩ := offset_price ha h hl hb hor hlen hmv hz₁ hu hc hf hp M h₁ h₂ a hstart
  obtain ⟨d⟩ := Direct.exists_list
  let r : Marks v M K := ⟨d,α,ha,u,hu',hu'',fun i => Mark.tests t ha hm hh (d.probe i)⟩
  obtain ⟨p,hp⟩ := marks_faults r
  obtain ⟨q,hq⟩ := light_faults hor hlen hy t ha h₁ d hs
  obtain ⟨b,hb⟩ := Faults.two p q
  refine ⟨b,?_⟩
  intro ρ z hρ hz
  obtain ⟨hx,hy⟩ := hb ρ z hz
  refine ⟨⟨t.delay,t.positive,t.phase.comp hρ.tendsto_atTop,d,α,ha,u,hu',hu'',?_,?_⟩⟩
  · intro i; exact hp ρ z hρ hx i
  · intro i ε hε; exact hq ρ z hρ hy i ε hε

end Critical.Shield.Alarm.Selection

