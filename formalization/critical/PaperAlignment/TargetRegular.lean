import PaperAlignment.TargetLine
import PaperAlignment.SecantDerivative
import PaperAlignment.CommonSegmentStrip

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem TargetTrack.strip_regular (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (hl : l₁ ≤ v.grid.k)
    (ht : v.grid.t l₁ ≤ t) (ht' : t ≤ (1+10*q.setup.δ/2)*v.grid.t l₁)
    (ha : ‖m₀‖ ≤ β/1024) :
    ∃ M J₀ C : ℝ, Meter.Regular (v.stripSample p z c k i l₁) t m₀ M J₀ C := by
  let f (u : ℝ) := atChord p z c (segmentAt k i u)
  have admissible (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      Inside L (f u) ∧ ‖kinetic (f u)‖ ≤ β/1024 := by
    have hu' := (h.2 _ (segment_mem hi hu)).2.1
    exact ⟨hu'.toInside,hu'.small.trans hs⟩
  have room (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : v.Room (-L,f u,0) :=
    v.room_end (admissible u hu).1 (admissible u hu).2
  obtain ⟨C,hC,hc'⟩ := v.chartStage_change hl
  obtain ⟨D,hD⟩ := h.lip w hx hz
  refine ⟨t/(β/2),q.setup.potential/v.startTime,C*D,?_,
    div_nonneg q.setup.bound v.startTime_pos.le,
    mul_nonneg (zero_le_one.trans hC) D.property,?_,?_⟩
  · intro u hu
    exact v.chart_gap hl ht ht' (room u hu) (admissible u hu).2 ha
  · intro u hu a
    unfold stripSample
    rw [(room u hu).chartStage_eq]
    exact (room u hu).bounded hl a
  intro r hr u hu
  have hm' : dist (segmentAt k i r) (segmentAt k i u) ≤ dist r u := by
    rw [Real.dist_eq,Real.dist_eq]
    exact segment_lip (Nat.zero_lt_of_lt hi) _ _ _
  have hf : dist (f r) (f u) ≤ (D:ℝ)*dist r u :=
    (hD.dist_le_mul _ (segment_mem hi hr) _ (segment_mem hi hu)).trans
      (mul_le_mul_of_nonneg_left hm' D.property)
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,dist_eq_norm] at hf
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hf
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hy : ∀ l m, |G (f r) l m - G (f u) l m| ≤ (D:ℝ)*dist r u := by
    intro l m
    rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((f r).2.2-(f u).2.2) (Trajectory.Body.index l m)).trans h₄
  have he : 0 ≤ (D:ℝ)*dist r u := by positivity
  refine ⟨?_,_,_,(room r hr).cube,(room u hu).cube,?_,?_,?_⟩
  · rw [mul_assoc]
    exact hc' (room r hr) (room u hu) he h₁ h₃ hy
  · unfold stripSample
    rw [(room r hr).chartStage_eq]
    exact (room r hr).kinetic_stage _
  · unfold stripSample
    rw [(room u hu).chartStage_eq]
    exact (room u hu).kinetic_stage _
  intro l m
  rw [(room r hr).point_eq.2.2,(room u hu).point_eq.2.2,mul_assoc]
  exact (hy l m).trans (le_mul_of_one_le_left he hC)


theorem TargetTrack.stopped_regular (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    (ha : ‖m₀‖ ≤ β/1024) (j : ℕ) :
    ∃ M J₀ C : ℝ, Meter.Regular (v.stoppedSample y p z c k i j) (v.stopTime y j) m₀ M J₀ C := by
  obtain ⟨hl,ht,h₁⟩ := ho.range j
  exact h.strip_regular w hx hz hs hi hl ht h₁ ha

theorem TargetTrack.table_valid (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Meter.Table.Valid (v.stripTable y p z c k i u) (chordAnchor p z k i) := by
  have he := Chord.safe_ends hx hz v.pos
  have ha := (chord_node he hi).trans (w.region.range.small.trans hs)
  refine ⟨ho.ordered,?_,?_,?_⟩
  · intro j _
    obtain ⟨_,_,_,hr⟩ := h.stopped_regular w hx hz hs hi ho ha j
    exact hr.marked hu
  · intro j _
    obtain ⟨_,_,_,hr⟩ := h.stopped_regular w hx hz hs hi ho ha j
    exact ⟨_,hr.safe _ (Ioo_subset_Icc_self hu)⟩
  intro j hj
  obtain ⟨hl,ht,h₁⟩ := ho.advance hj
  obtain ⟨_,_,_,hr⟩ := h.strip_regular w hx hz hs hi hl ht h₁ ha
  exact ⟨_,(hr.safe u (Ioo_subset_Icc_self hu)).origin⟩

theorem TargetTrack.table_derivatives (h : v.TargetTrack J R T ρ₀ p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y) :
    ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 → ∀ j : ℕ, ∀ᵐ x ∂μ₀,
      HasDerivAt (fun r => Meter.reaction ((v.stripTable y p z c k i r).d j)
        (v.stopTime y j) (chordAnchor p z k i) x) ((v.stripTable y p z c k i u).P j x) u := by
  have he := Chord.safe_ends hx hz v.pos
  have ha := (chord_node he hi).trans (w.region.range.small.trans hs)
  have he' (j : ℕ) : ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 → ∀ᵐ x ∂μ₀,
      HasDerivAt (fun r => Meter.reaction ((v.stripTable y p z c k i r).d j)
        (v.stopTime y j) (chordAnchor p z k i) x) ((v.stripTable y p z c k i u).P j x) u := by
    obtain ⟨_,_,_,hr⟩ := h.stopped_regular w hx hz hs hi ho ha j
    exact hr.derivative
  filter_upwards [ae_all_iff.mpr he'] with u hu ht j
  exact hu j ht

end Gauge
end Critical.Shield.Method.Vary
