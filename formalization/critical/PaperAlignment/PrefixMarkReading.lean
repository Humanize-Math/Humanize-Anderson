import PaperAlignment.PrefixChargeFaces
import PaperAlignment.PrefixMarkDrift

/-! The observable is computed from the actual marked inverse on the
same probability space. Control the clock up to one log unit on either side. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance prefixMarkedReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
variable {x : ℝ}

open Alarm.Mass Set OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {t : ℝ}

def prefixMarkedField (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (z : Space Ω) :=
  effectiveMarked (green a.a (radiusTime x)) (-(a.pre j).V z)

def prefixJ (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) :=
  ∫ z, (⟪unitVector,prefixMarkedField a j x z unitVector⟫_ℂ).re ∂supply P

theorem prefixJ_before {scope : Course (Space Ω) m → Prop}
    (b : Visit (law P : Measure (Space Ω)) scope) :
    prefixJ P b.p b.j (b.p.r.logPoint (b.j+1)) = Mark.zeroMode b 0 := by
  rw [Mesh.logPoint,min_eq_left b.inside]
  rfl

theorem prefixJ_initial {scope : Course (Space Ω) m → Prop}
    (b : Visit (law P : Measure (Space Ω)) scope) :
    prefixJ P b.p 0 (b.p.r.logPoint 0) = Mark.initialJ b := by
  rw [Mesh.logPoint,Nat.zero_min]
  rfl

theorem mark_near_coordinate (hl : Tendsto (length v) atTop atTop)
    (hM : Tendsto (margin v) atTop (𝓝 M)) {s : ℕ → ℝ}
    (ht : ∀ n, |s n - (v n).p.r.logPoint ((v n).j+1)| ≤ 1) :
    Tendsto (fun n => prefixCoordinate (v n).p (s n)) atTop (𝓝 M) := by
  refine hM.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hl))
  let b := v n
  have hn := b.p.i.length_pos
  rw [Real.dist_eq,Alarm.margin,prefix_margin_eq]
  have he : (1+b.p.x - (b.p.r.logPoint (b.j+1)-b.p.r.logPoint 0)/b.p.i.length)
      - prefixCoordinate b.p (s n) = (s n-b.p.r.logPoint (b.j+1))/b.p.i.length := by
    unfold prefixCoordinate
    ring
  rw [he,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (ht n) hn.le

theorem mark_near_limit (hl : Tendsto (length v) atTop atTop)
    (hx : Tendsto (fun n => (v n).p.x) atTop (𝓝 x))
    (hM : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M) {s : ℕ → ℝ}
    (ht : ∀ n, |s n - (v n).p.r.logPoint ((v n).j+1)| ≤ 1) :
    Tendsto (fun n => Mark.scalarJ (v n).p.x (prefixCoordinate (v n).p (s n)))
      atTop (𝓝 (Mark.scalarJ x M)) :=
  ((hx.const_add 1).div (mark_near_coordinate hl hM ht) hp.ne').rpow_const (Or.inr (by norm_num))

end Critical.Shield.Method
