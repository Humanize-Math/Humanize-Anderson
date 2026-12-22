import Critical.AlarmOffSettled
import PaperAlignment.ShapeDriftInitial
import PaperAlignment.ShapeDriftExterior
import PaperAlignment.ShapeMasksPaid
import PaperAlignment.ShapeAlarmScore

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped ENNReal FixedMass Topology InnerProductSpace
local instance instDriftExcludedLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 114000

variable {β L B H M J : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ}

open Method.PointCut.Look (OnSegment)
open TwoLoop.Return.FinitePart (segment)
variable {γ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}

private theorem drift_split_masks {U V : ℕ → Prop} (h : ∀ n, U n ∨ V n) :
    (∃ η : ℕ → ℕ, StrictMono η ∧ ∀ n, U (η n)) ∨
    (∃ η : ℕ → ℕ, StrictMono η ∧ ∀ n, V (η n)) := by
  by_cases hu : ∃ᶠ n in atTop, U n
  · exact Or.inl (extraction_of_frequently_atTop hu)
  · have hv : ∀ᶠ n in atTop, V n := (not_frequently.mp hu).mono fun n hn => (h n).resolve_left hn
    exact Or.inr (extraction_of_frequently_atTop hv.frequently)

theorem Occupied.vary_masked_impossible (hχ : OnSegment χ φ ψ) (h : Occupied (supply P) (Alarm.length v) γ H A E)
    (he : ∀ n, E n ⊆ (v n).site.relaxed)
    (hH : 0 ≤ H) (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hs : ∀ n, (v n).Trusted) (hc : SegmentClipping W φ ψ H B) (u : Family m)
    {X : ℕ → Space Ω → ℕ → ℝ} (hx : Exterior (supply P) (Alarm.length v) H A X)
    {F : ℕ → EuclideanRealL2} {bad : ℕ → ℕ → Set (Space Ω)}
    (hb : ∀ k, Cheap (supply P) (Alarm.length v) H (bad k))
    {J : ℝ} (ho : VaryByMasks hr F X bad J) (ht : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) : False := by
  obtain ⟨ρ,ω,ha,hf,hω⟩ := h.vary_focused hχ hH a hr hs hc u.profiles hx F hb
  have hc' := (ho.identified ht h.length a.matrices).compact u a.matrices h.length
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  rcases drift_split_masks (fun n => (v (ρ n)).site.see (ω n)
      ((hr _).reflects _ _ ((v _).p.r.pos _)) (he _ (hω n))) with
    ⟨t,htt,hg⟩|⟨t,htt,hg⟩
  · obtain ⟨_,_,⟨e⟩⟩ := hc'.probes (ρ ∘ t) (ω ∘ t) 0 (sub_along ha htt) (hf.sub htt)
      (fun n => Classical.choice (hg n))
    exact e.exclude ht ha.size hd (by linarith only [hh])
  · choose p hp using hg
    obtain ⟨_,_,⟨e⟩⟩ := hc'.tests (ρ ∘ t) (ω ∘ t) 0 (sub_along ha htt) (hf.sub htt) p hp
    exact e.exclude ht ha.size hd hj hJ

def VarySettled (hr : ∀ n, (v n).p.Origin W (χ n) L B) (A : ℕ → Set (Space Ω)) (H J : ℝ) :=
  ∃ (F : ℕ → EuclideanRealL2) (X : ℕ → Space Ω → ℕ → ℝ) (b : Faults v (ticket H)),
    Exterior (supply P) (length v) H A X ∧ VaryByMasks hr F X b.bad J

theorem vary_raw_settled (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shrink W (χ n) (v n) (A n) (κ n))
    (s : Alarm.Schedule v)
    (hd : Changes v (ticket H) s.a s.pos (fun n => siteRaw W (χ n) v s.left s.right n))
    (hm : Marks v (ticket H) J) : VarySettled hr A H J := by
  obtain ⟨b,hb⟩ := s.vary_purchased hr hl a.matrices hd hm
  exact ⟨s.target,_,b,vary_raw_exterior hH hl a hr hk hs s.left s.right,hb⟩

theorem vary_later_settled (hχ : OnSegment χ φ ψ) (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shrink W (χ n) (v n) (A n) (κ n))
    (hmv : MovingProbes m) (hlm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (step : ∀ n, (v n).Retained) (ha : VaryAnchors W χ L B step)
    (s : Alarm.Schedule v)
    (hd : Changes v (ticket H) s.a s.pos (s.cutReading step))
    (hm : Marks v (ticket H) J) : VarySettled hr A H J := by
  obtain ⟨b,hb⟩ := s.vary_purchased hr hl a.matrices hd hm
  have hc : MassData step := ha.mass hχ hr hl a.near (by intro n; rw [a.symbol]; rfl) a.clock
  let e := s.signs step (Faults.empty v M)
  exact ⟨s.target,_,b,vary_later_exterior e hχ hr hmv hl hlm hp hc hH hk hs,hb⟩

theorem VarySettled.impossible (hχ : OnSegment χ φ ψ) {hr : ∀ n, (v n).p.Origin W (χ n) L B} (d : VarySettled hr A H J)
    (hl : Tendsto (length v) atTop atTop) (hk : Tendsto κ atTop (𝓝 0))
    (ht : ∀ n, Trial W (χ n) (v n) (A n) (κ n) (κ n) H)
    (a : Reference v) (hH : 0 ≤ H) (hc : SegmentClipping W φ ψ H B) (u : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) : False := by
  obtain ⟨_,_,b,hx,he⟩ := d
  have hu : Occupied (supply P) (length v) κ H A (fun n => (v n).site.relaxed) :=
    ⟨hl,hk,fun n => (ht n).2.2.1,fun n => (ht n).2.2.2⟩
  exact hu.vary_masked_impossible hχ (fun _ => Set.Subset.rfl) hH a hr (fun n => (ht n).1)
    hc u hx (cheap_ticket b) he hT hh hj hJ

end Critical.Shield.Alarm.OffBall
end
