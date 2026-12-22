import Critical.ContactSurveyQuota

/-! Include the terminal truncated interval in the same full scan.
Both fields come from the same pre-insertion potential. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

theorem AdmissibleRecord.corridor (e : AdmissibleRecord W φ q m L B J a) :
    Record.Corridor a.i.length a.i := by
  obtain ⟨N,p,r,h,_,_,_,_,_,_,rfl⟩ := e
  change Record.Corridor p.i.length p.i
  rw [p.size.length]
  exact p.size

variable {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {x : ℝ}

theorem scan_arc (hj : j ≤ b.j)
    (hx : x ∈ Icc ((full b).logRadius j) ((full b).logRadius (j+1))) :
    x ∈ b.p.r.arc j := by
  have h₀ := hj.trans_lt b.inside
  rw [Mesh.arc,Mesh.logPoint,Mesh.logPoint,min_eq_left h₀.le,min_eq_left h₀]
  exact hx

theorem retained_arc (r : b.Retained) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    x ∈ Icc ((full b).logRadius j) ((full b).logRadius (j+1)) := by
  rw [Visit.Retained.logRadius,if_pos hj,Visit.Retained.logRadius] at hx
  refine ⟨hx.1,hx.2.trans ?_⟩
  split
  · exact le_rfl
  · have he : j = r.k := by omega
    subst j
    exact Real.log_le_log (Real.sqrt_pos.mpr b.positive) (Real.sqrt_le_sqrt r.next.le)

theorem retained_field (h : b.p.Origin W φ L B) (r : b.Retained) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    courseField b.p j x = r.field j x := by
  rw [track_field (full b) h (hj.trans r.prior) (retained_arc r hj hx)]
  funext z
  unfold OffBall.Source.Scan.Track.field Visit.Retained.field
  rw [min_eq_left hj]
  rfl

theorem cost_first_zero (x : ℝ) (C : Ends (Fin 1) → ℂ) :
    Force.cost 0 x C = radiusTime x * ∫ z, ‖C z‖ := by
  simp only [Force.cost,weighed,mul_zero,zero_mul,Real.exp_zero,one_mul,radiusTime]
  field_simp
  ring

end Critical.Shield.Method
