import PaperAlignment.SinglePostVariance
import PaperAlignment.SingleRecordBound

/-! Part II, §19. The matched estimate, the post-decision entry estimates
and the change-of-measurement bound apply at exactly the same endpoint. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance singleCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source



open Alarm.Mass.Force Reset.Comparison
variable {A H c : ℝ}

theorem Tilt.Data.cap_variance (h : Tilt.Data W φ m L B J A rates e H)
    (s : Readout.Schedule c) (hs : s.β = β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      ∀ (p : Record.Point (scale j) L) (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
        (h₀ : Start φ (Seed.copy W 0) q.setup (L+1) B (scale j) p.i),
        Fits q.setup (scale j) ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic →
        ∀ {x : Trajectory.Body}, Trajectory.Body.G x = p.G →
        matrixCube p.G (1/Real.sqrt (scale j)) →
        Half.Domain W φ m L B J A (Tilt.course W φ m p r h₀ p.c) →
        let Z := terminalEntry s j (m.live W φ p.i r B p.c p.kinetic (Readout.reference p)
          h₀.good.2.1.1 r.k).start.A
        MemLp Z 2 (supply P) ∧ ProbabilityTheory.variance Z (supply P) ≤ C/scale j := by
  obtain ⟨g⟩ := h.bounds.family
  obtain ⟨C,hC,hv⟩ := h.post_variance
  obtain ⟨D,hD,he⟩ := PointCut.post_entries h
  refine ⟨(3/2)*C+3/48,by positivity,?_⟩
  filter_upwards [scale_tendsto.eventually hv,scale_tendsto.eventually he,
    scale_tendsto.eventually (record_bound W φ m L B g.profiles D)] with j h₁ h₂ h₃
  intro p r h₀ ht hp x hx hG hh Z
  let a := Tilt.course W φ m p r h₀ p.c
  let t := r.logPoint r.k
  let u := r.onArc le_rfl (r.arc_left r.k)
  let y := recordContact W φ m p r h₀ ht hp h.close u
  have heq : y.field = courseField a r.k t := by
    change y.field = arcPotential y.a y.b t
    have hu : t = -y.s := (neg_neg t).symm
    rw [hu]
    exact (funext y.arc_field).symm
  have hr : -u.s = t := neg_neg t
  have hS : y.S = (s.d j)^2 := by
    change RealAxis.HeatSymbol.time (-r.logPoint r.k) = _
    rw [r.logPoint_time,min_self,r.stop,s.cap_eq,hs]
  have hv' : ProbabilityTheory.variance (Alarm.Kernel.constant y.field) (supply P) ≤ C/scale j := by
    rw [heq]
    exact h₁ p.size.length p.size.length hh
  have hE : Arc.Entries (supply P) 2 (peeling (-u.s)) (Real.exp (-u.s)) y.field
      (D*Arc.Scale.price (scale j) 2) := by
    rw [heq,hr]
    exact h₂ p.size.length p.size.length hh 2 (by decide)
  obtain ⟨hl,hu⟩ := h₃ p r h₀ ht hp h.close u hx hG hE s j hS
  refine ⟨hl,hu.trans ((add_le_add (mul_le_mul_of_nonneg_left hv'
    (by norm_num : (0:ℝ) ≤ 3/2)) le_rfl).trans_eq ?_)⟩
  ring

end Critical.Shield.Method
