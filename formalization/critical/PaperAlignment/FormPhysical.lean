import PaperAlignment.FormPrices
import PaperAlignment.FormRows
import PaperAlignment.PrefixDrift

/-! The two physical branches produce the same simultaneous estimates
with exact marked mass. No test estimates or projection bounds remain
among the inputs. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 150000
variable {x : ℝ}

structure PhysicalTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B))
    (H x M : ℝ) where
  r : Reference v
  s : Alarm.Schedule v
  d : Marks v (ticket H) (Mark.scalarJ x M)
  X : ℕ → Space Ω → ℕ → ℝ
  heat : s.α = 1/4
  markedHeat : d.α = 1/4
  scalar : d.c = Mark.scalarJ x M
  costs : Changes v (ticket H) s.a s.pos X
  rows : ProjectionRows v s.target X M
  outside : ∀ (A : ℕ → Set (Space Ω)) (κ : ℕ → ℝ), Tendsto κ atTop (𝓝 0) →
    (∀ n, Shrink W φ (v n) (A n) (κ n)) → Exterior (supply P) (length v) H A X

theorem PeelControl.physical_tests (he : PeelControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hH : 0 ≤ H) (hc : Clipping W φ H B)
    (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (t : Timing v) (hx : Tendsto (fun n => (v n).p.x) atTop (𝓝 x))
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (hi : (∀ n, (v n).site.microscopic) ∨ (∀ n, ¬ (v n).site.microscopic)) :
    Nonempty (PhysicalTests W φ v H x M) := by
  obtain ⟨e,h⟩ := he.prefix
  obtain ⟨a⟩ := exists_rareWeightedProbeFamily
  have hd := d.profiles
  have hmv := d.moving
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  have hu : min e.z 1 ≤ 1 := min_le_right _ _
  have hα : (0:ℝ) < 1/4 := by norm_num
  have h₁ : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have h₂ : (1:ℝ)/4 ≤ 1 := by norm_num
  have ho n := (ha n).1.origin
  obtain ⟨r⟩ := AdmissibleRecord.reference hv (fun n => (ha n).1)
  have h₄ := h.vanishing hv ha hmv a hα h₁
  have h₅ := h.capped hv ha
  have h₆ := Boot.size_record hv (fun n => (ha n).1)
  have h₇ := he.mark_scalar hb d hv ha t hx hm hp 0
  have hlim := Mark.from_zeroMode hd hmv ho hv hz hu e.rate e.strength h₅ t h₇
  have hu' := ge_of_tendsto h₇ (Eventually.of_forall fun n => Mark.nonnegative (ho n) 0)
  rcases hi with hi|hi
  · obtain ⟨b,hb₁,hb₂⟩ := Mark.raw_marks_exact hd hl hb ho hv hmv hz hu e.rate e.strength
      h₅ (ticket H) hα h₁ h₂ (by positivity) h₆ hi t hlim hu' le_rfl
    let s := Flux.early t a hα le_rfl
    refine ⟨⟨r,s,b,siteRaw W φ v s.left s.right,rfl,hb₂,hb₁,?_,
      s.raw_rows ho hv r hm hp hi,?_⟩⟩
    · exact Scan.raw_changes hd hl hb ho hv hmv hz hu e.rate e.strength h₅ (ticket H)
        hi t a hα h₁ le_rfl h₄ (Boot.initial_ticket hd hl hb ho hv hmv hi t s h₁
          hc r (by positivity) h₆)
    · exact fun _ _ hk hs => raw_exterior hH hv r ho hk hs s.left s.right
  let step n := Classical.choice (Visit.after_start (v := v n) (ho n).regular (hi n))
  have hr := he.retained_anchors hb d hv ha step
  obtain ⟨b,hb₁,hb₂⟩ := Mark.cut_marks_exact hd hl hb ho hv hmv hz hu e.rate e.strength h₅
    (ticket H) hα h₁ h₂ step t hlim hu' le_rfl
  let s := Flux.late t a hα le_rfl hv
  refine ⟨⟨r,s,b,s.cutReading step,rfl,hb₂,hb₁,?_,s.cut_rows ho hv r hm hp hmv step hr,?_⟩⟩
  · exact Scan.cut_changes hd hl hb ho hv hmv hz hu e.rate e.strength h₅ (ticket H) step t a
      hα h₁ le_rfl h₄
  · have hm' : MassData step := hr.mass ho hv r.near (by intro n; rw [r.symbol]; rfl) r.clock
    exact fun _ _ hk hs => later_exterior (s.signs step (Faults.empty v M)) ho hmv hv hm hp
      hm' hH hk hs

end Critical.Shield.Method

#print axioms Critical.Shield.Method.PeelControl.physical_tests