import PaperAlignment.FormPhysical
import Critical.AnnulusBallSettled
import PaperAlignment.FormShortRaw
import PaperAlignment.FormShortVanish
import PaperAlignment.PrefixThermalCoupled

/-! Choose a schedule whose smoothed field uses the prescribed width.
Only the auxiliary marked schedule retains the quarter-time heat. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance shortFieldPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [ζ₀ : PrefixWidth] {u : ThermalRange}
local notation "σₕ" => ζ₀.σ

theorem short_points (h : PeelControl_σ W φ q m L B J rates u)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    Scan.PointEstimates_σ v u.f u.z u.c := by
  intro K hK
  filter_upwards [hl.eventually (h K hK)] with n hn
  intro j hj t ht
  obtain ⟨he,hp,hb⟩ := ha n
  have hx := scan_arc (b := v n) hj ht
  have h₀ := hn (v n).p rfl he j (hj.trans (v n).inside.le) t hx
    ⟨fun i hi => hb i (by omega),fun y hy _ => hb j (by omega) y hy,
      (hb j (by omega) t hx).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => hp i (hi.trans_le hj))
  have hh := h₀.2.2
  rw [PeelPoints_σ,Scan.track_field (Scan.full (v n)) he.origin hj ht] at hh
  exact hh

structure ShortTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B))
    (H x M : ℝ) where
  r : Reference v
  s : Alarm.Schedule v
  d : Marks v (ticket H) (Mark.scalarJ x M)
  X : ℕ → Space Ω → ℕ → ℝ
  heat : s.α = σₕ
  markedHeat : d.α = 1/4
  scalar : d.c = Mark.scalarJ x M
  costs : Changes v (ticket H) s.a s.pos X
  rows : ProjectionRows v s.target X M
  outside : ∀ (A : ℕ → Set (Space Ω)) (κ : ℕ → ℝ), Tendsto κ atTop (𝓝 0) →
    (∀ n, Shielded W φ (v n) (A n) (κ n)) → Exterior (supply P) (length v) H A X

theorem PeelControl.short_tests (he : PeelControl W φ q m L B J rates e)
    (hthermal : PeelControl_σ W φ q m L B J rates u) (huz : u.z ≤ 1)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hH : 0 ≤ H) (hc : Clipping W φ H B)
    (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (t : Timing v) (hx : Tendsto (fun n => (v n).p.x) atTop (𝓝 x))
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (hi : (∀ n, (v n).site.microscopic) ∨ (∀ n, ¬ (v n).site.microscopic)) :
    Nonempty (ShortTests W φ v H x M) := by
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
  have h₀ := short_points hthermal hv ha
  have h₄ := short_vanishing hd ho hv u.strength u.top huz u.rate h₀ hmv a ζ₀.pos le_rfl
  have hsmall : σₕ ≤ 1/4 := by linarith only [ζ₀.bound]
  have h₅ := h.capped hv ha
  have h₆ := Boot.size_record hv (fun n => (ha n).1)
  have h₇ := he.mark_scalar hb d hv ha t hx hm hp 0
  have hlim := Mark.from_zeroMode hd hmv ho hv hz hu e.rate e.strength h₅ t h₇
  have hu' := ge_of_tendsto h₇ (Eventually.of_forall fun n => Mark.nonnegative (ho n) 0)
  rcases hi with hi|hi
  · obtain ⟨b,hb₁,hb₂⟩ := Mark.raw_marks_exact hd hl hb ho hv hmv hz hu e.rate e.strength
      h₅ (ticket H) hα h₁ h₂ (by positivity) h₆ hi t hlim hu' le_rfl
    let s := Flux.early t a ζ₀.pos hsmall
    refine ⟨⟨r,s,b,siteRaw W φ v s.left s.right,rfl,hb₂,hb₁,?_,
      s.raw_rows ho hv r hm hp hi,?_⟩⟩
    · exact Scan.raw_changes_σ hd hl hb ho hv hmv u.top huz u.rate u.strength h₀ (ticket H)
        hi t a ζ₀.pos le_rfl hsmall h₄ (Boot.initial_ticket_σ hd hl hb ho hv hmv hi t s le_rfl
          hc r (by positivity) h₆)
    · exact fun _ _ hk hs => shield_raw_exterior hH hv r ho hk hs s.left s.right
  let step n := Classical.choice (Visit.after_start (v := v n) (ho n).regular (hi n))
  have hr := he.retained_anchors hb d hv ha step
  obtain ⟨b,hb₁,hb₂⟩ := Mark.cut_marks_exact hd hl hb ho hv hmv hz hu e.rate e.strength h₅
    (ticket H) hα h₁ h₂ step t hlim hu' le_rfl
  let s := Flux.late t a ζ₀.pos hsmall hv
  refine ⟨⟨r,s,b,s.cutReading step,rfl,hb₂,hb₁,?_,s.cut_rows ho hv r hm hp hmv step hr,?_⟩⟩
  · exact Scan.cut_changes_σ hd hl hb ho hv hmv u.top huz u.rate u.strength h₀ (ticket H) step t a
      ζ₀.pos le_rfl hsmall h₄
  · have hm' : MassData step := hr.mass ho hv r.near (by intro n; rw [r.symbol]; rfl) r.clock
    exact fun _ _ hk hs => shield_later_exterior (s.signs step (Faults.empty v M)) ho hmv hv hm hp
      hm' hH hk hs

end Critical.Shield.Method

#print axioms Critical.Shield.Method.PeelControl.short_tests
