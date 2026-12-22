import PaperAlignment.TargetRegular

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1220000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))


variable {ρ₀ : ℝ}

theorem TargetTrack.strip_raw_derivative (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    (hm : ‖m₀‖ ≤ β/1024) (N : ℝ) :
    ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 → ∀ j : ℕ,
      let a := chordAnchor p z k i
      let g := v.stripTable y p z c k i u
      HasDerivAt (v.stripRaw y N p z c k i j m₀)
        (Meter.measuredShift μ₀ N (g.t j) a (g.d j) (g.P j) m₀) u := by
  have he := Chord.safe_ends hx hz v.pos
  have ha := (chord_node he hi).trans (w.region.range.small.trans hs)
  filter_upwards [h.table_derivatives w hx hz hs hi ho] with u hu hr j
  obtain ⟨_,_,_,hc⟩ := h.stopped_regular w hx hz hs hi ho ha j
  obtain ⟨_,_,_,hb⟩ := h.stopped_regular w hx hz hs hi ho hm j
  obtain ⟨_,ht⟩ := hb.track
  refine ht.differentiate_fixed (hc.marked hr) hr ?_ (hu hr j)
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s h₀ x
  exact ((hc.safe _ h₀).origin.solve x).1

theorem TargetTrack.strip_segment (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    (hm : ‖m₀‖ ≤ β/1024) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    let a := chordAnchor p z k i
    let g := v.stripTable y p z c k i u
    Meter.SegmentSafe (g.d j) (g.t j) a m₀ (g.t j/(β/2)) := by
  intro a g r hr
  have he := Chord.safe_ends hx hz v.pos
  have ha : ‖a‖ ≤ β/1024 := (chord_node he hi).trans (w.region.range.small.trans hs)
  have hc : ‖Meter.segmentAt a m₀ r‖ ≤ β/1024 := by
    have hh : Meter.segmentAt a m₀ r = (1-r) • a + r • m₀ := by
      rw [Meter.segmentAt,smul_sub,sub_smul,sub_smul,one_smul,one_smul]
      abel
    rw [hh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left hm hr.1)).trans_eq (by ring)
  obtain ⟨hl,ht,h₁⟩ := ho.range j
  have hx' := (h.2 _ (segment_mem hi (Ioo_subset_Icc_self hu))).2.1
  have hg := hx'.small.trans hs
  exact (v.chart_gap hl ht h₁ (v.room_end hx'.toInside hg) hg hc).origin


theorem TargetTrack.secant_regular (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k)
    (hl : l₁ ≤ v.grid.k) (ht : v.grid.t l₁ ≤ t)
    (ht' : t ≤ (1+10*q.setup.δ/2)*v.grid.t l₁) (ha : ‖m₀‖ ≤ β/1024) :
    ∃ M J₀ C : ℝ,
      Meter.Regular (v.chartStage l₁ ∘ secantPath p z c k i) t m₀ M J₀ C ∧
      Meter.Regular (v.gridPhase l₁ ∘ secantPath p z c k i) t m₀ M J₀ C := by
  obtain ⟨_,_,_,hr⟩ := h.strip_regular w hx hz hs hi hl ht ht' ha
  exact ⟨_,_,_,hr,grid_regular_of_chart hr⟩



theorem TargetTrack.terminal_grid (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    (hm : ‖m₀‖ ≤ β/1024) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    let a := chordAnchor p z k i
    let j := v.grid.firstFace y
    let f := secantPath p z c k i
    let t := radiusTime y
    (∃ M J₀ C : ℝ, Meter.Regular (v.chartStage j ∘ f) t a M J₀ C) ∧
      Meter.SegmentSafe ((v.chartStage j ∘ f) u) t a m₀ (t/(β/2)) ∧
      Meter.SegmentSafe ((v.gridPhase j ∘ f) u) t a m₀ (t/(β/2)) := by
  intro a j f t
  have ha := (chord_node (Chord.safe_ends hx hz v.pos) hi).trans (w.region.range.small.trans hs)
  obtain ⟨M,I,E,h₁⟩ := h.stopped_regular w hx hz hs hi ho ha (v.grid.firstFace y+1)
  have h₂ := h.strip_segment w hx hz hs hi ho hm hu (v.grid.firstFace y+1)
  obtain ⟨he,ht⟩ := v.strip_terminal_data p z y c k i
  simp only [stripTable,he,ht] at h₁ h₂
  exact ⟨⟨M,I,E,h₁⟩,h₂,grid_segment_of_chart h₂⟩



theorem TargetTrack.line_derivative (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T) (hi : i < k)
    (hw : PowerWindow W φ m B J R N (ε/2))
    (hβ : β ≤ 1/100000000) (he : 0 < ε) (hn : 2 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hs : 1/Real.sqrt L ≤ β/1024) (ho : v.Observation (-N/100))
    (hm : ‖kinetic b‖ ≤ β/1024)
    (hx : p ∈ v.ReadingDomain N J R ε b) (hz : z ∈ v.ReadingDomain N J R ε b) :
    ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (v.lineRead N b p z c k i)
        ((v.stripTable (-N/100) p z c k i u).response μ₀ N (chordAnchor p z k i) (kinetic b)) u := by
  let j := v.grid.firstFace (-N/100)+1
  let f := v.stripRaw (-N/100) N p z c k i j (kinetic b)
  have heq (u : ℝ) : f u = v.faceRaw N b (atChord p z c (segmentAt k i u)) :=
    v.raw_terminal N b p z c k i u
  have hn' : 0 < N := by linarith only [hn]
  have hh : v.lineRead N b p z c k i = fun u => N • Meter.coordinates (f u) := by
    funext u
    rw [heq]
    exact v.face_normalize hn' b _
  filter_upwards [h.strip_raw_derivative w hx.1 hz.1 hs hi ho hm N] with u hu' ht
  have hd : DifferentiableAt ℝ Meter.coordinates (f u) := by
    rw [heq]
    exact face_smooth hw hβ he hn hl hu
      (h.into hx.2.2 hz.2.2 (segment_mem hi (Ioo_subset_Icc_self ht)))
  rw [hh]
  exact (hd.hasFDerivAt.comp_hasDerivAt u (hu' ht j)).const_smul N

end Gauge
end Critical.Shield.Method.Vary
