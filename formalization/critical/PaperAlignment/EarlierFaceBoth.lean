import PaperAlignment.EarlierFaceEnergy
import PaperAlignment.EarlierFaceTime
import PaperAlignment.EarlierTrialAll

/-! Recover both sides of a mesh change from actual first-face bounds. The post-change estimate is a limit inside the following closed arc. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceBothUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


variable {D : Set (ℕ → Ω)} {a b F : ℝ} {p : PT}

theorem face_first (hl : j < s.grid.k) {t : ℝ} (ht : s.grid.logPoint j < t)
    (hu : t ≤ s.grid.logPoint (j+1)) :
    s.grid.firstFace t = j := by
  have he := s.grid.first_le hu
  have hu' := hu.trans (s.grid.logPoint_mono hl)
  have hf := s.grid.first_spec ((s.grid.logPoint_mono (Nat.zero_le _)).trans ht.le) hu'
  refine le_antisymm he (le_of_not_gt fun hj => ?_)
  exact not_le.mpr ht (hf.2.2.trans (s.grid.logPoint_mono hj))

theorem face_apply {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (hh : s.grid.firstFace t = j) (hi : i ≤ endIndex)
    (hp : ∀ e : s.Shot t, Bound ν₀ n (D.indicator (d.rowEntry hi X e.bound e.arc p)) F) :
    Bound ν₀ n (D.indicator (d.rowEntry hi X hj ht p)) F := by
  subst j
  exact hp ⟨hj,ht⟩

theorem face_both (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (ht : (fz) < s.grid.logPoint s.grid.k) (hu : (fz) < b)
    (hD : MeasurableSet D)
    (hp : ∀ t ∈ Set.Ico (fz) b, ∀ e : s.Shot t,
      Bound ν₀ n (D.indicator (d.rowEntry hi X e.bound e.arc p)) F) :
    Bound ν₀ n (D.indicator (d.rowEntry hi X hj.le (s.grid.arc_right j) p)) F ∧
    Bound ν₀ n (D.indicator (d.rowEntry hi X hj (s.grid.arc_left (j+1)) p)) F := by
  have hl : j+1 < s.grid.k := by
    exact lt_of_not_ge fun h => not_le.mpr ht (s.grid.logPoint_mono h)
  constructor
  · exact d.face_apply X hj.le (s.grid.arc_right j) (face_first hj (s.grid.log_rise hl) le_rfl)
      hi (hp _ ⟨le_rfl,hu⟩)
  have he : (fz) < s.grid.logPoint (j+1+1) := by
    by_cases h : j+1+1 < s.grid.k
    · exact s.grid.log_rise h
    exact ht.trans_le (s.grid.logPoint_mono (not_lt.mp h))
  obtain ⟨t,_,hs,hc⟩ := exists_seq_strictAnti_tendsto' (lt_min hu he)
  have ht' (n : ℕ) : t n ∈ s.grid.arc (j+1) :=
    ⟨(hs n).1.le,((hs n).2.trans_le (min_le_right _ _)).le⟩
  let V (n : ℕ) := d.rowEntry hi X hj (ht' n) p
  let U := d.rowEntry hi X hj (s.grid.arc_left (j+1)) p
  have hb (m : ℕ) : Bound ν₀ n (D.indicator (V m)) F :=
    d.face_apply X hj (ht' m) (face_first hl (hs m).1 (ht' m).2) hi
      (hp (t m) ⟨(hs m).1.le,(hs m).2.trans_le (min_le_left _ _)⟩)
  have hv (z : ℕ → Ω) : Tendsto (fun n => V n z) atTop (𝓝 (U z)) :=
    face_report_time ((h₀).contact hj (s.grid.arc_left (j+1)))
      (fun n => (h₀).contact hj (ht' n)) (fun _ => rfl) (fun _ => rfl)
        hc.neg z (forward (r₀) w.2.1.2.1 X).2.1 (d.driver hi X (j+1) z) p
  have hv' (z : ℕ → Ω) : Tendsto (fun n => D.indicator (V n) z) atTop (𝓝 (D.indicator U z)) := by
    by_cases hz : z ∈ D
    · simp only [Set.indicator_of_mem hz]
      exact hv z
    simp only [Set.indicator_of_not_mem hz]
    exact tendsto_const_nhds
  refine ⟨(hb 0).pos,(d.rowEntry_measured_global hi X hj (s.grid.arc_left (j+1)) p).indicator hD,?_⟩
  exact (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun m => (hb m).measured) _ (.of_forall hv')).trans
    (liminf_le_of_le (h:=fun b' hh => by
      obtain ⟨m,hm⟩ := hh.exists
      exact hm.trans (hb m).upper))

theorem face_indicator (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (ht : (fz) < s.grid.logPoint s.grid.k) (hu : (fz) < b)
    (hD : MeasurableSet D) (hn : n ≠ 0)
    (hp : ∀ t ∈ Set.Ico (fz) b, ∀ e : s.Shot t,
      Bound ν₀ n (D.indicator (d.rowEntry hi X e.bound e.arc p)) F) :
    Bound ν₀ n (D.indicator (d.faceEntry hi X hj p)) (F+F) := by
  obtain ⟨h₁,h₂⟩ := d.face_both X hi hj ht hu hD hp
  have he : D.indicator (d.faceEntry hi X hj p) =
      fun z => D.indicator (d.rowEntry hi X hj (s.grid.arc_left (j+1)) p) z -
        D.indicator (d.rowEntry hi X hj.le (s.grid.arc_right j) p) z := by
    funext z
    by_cases hz : z ∈ D <;> simp [hz,faceEntry]
  rw [he]
  exact h₂.sub h₁ hn


end Board
end Gauge
end Critical.Shield.Method.Vary
end