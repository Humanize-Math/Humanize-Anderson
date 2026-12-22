import Critical.ContactArcFace
import Critical.ContactArcMoments

/-! Exact jump of the dimensionless mean at a mesh node. -/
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

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

def trackEntry (j : ℕ) (x : ℝ) :=
  arcEntry (Readout.reference p) (m.reached W φ q p r h j).start x

include ht hp hd in
theorem track_integrable {j : ℕ} (hj : j ≤ r.k) {x : ℝ} (hx : x ∈ r.arc j) :
    Integrable (m.trackEntry W φ q p r h j x) (Seed.product P : Measure (ℕ → Ω)) := by
  let y := m.physicalContact W φ q p r h (r.onArc hj hx) ht hp hd
  have hh : 0 < micro (L+1) B p.i := (r.pos 0).trans_eq r.start
  have hu (z) : ‖y.b.V z‖ ≤ q.setup.potential/micro (L+1) B p.i :=
    Alarm.physical_bound W φ m (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r ht h hp (point_mass p.size.length p.mass) 0 (restore W z) j hj
  have he : m.trackEntry W φ q p r h j x = arcEntry y.a y.b (-y.s) := by
    rw [show -y.s = x from neg_neg x]
    rfl
  rw [he]
  have hb (z) := y.arc_bound (div_nonneg q.setup.bound hh.le) le_rfl z (hu z)
  exact (integrable_const _).mono' y.arc_meas.aestronglyMeasurable (.of_forall hb)

variable {j : ℕ} {κ J : ℝ}

include ht hp hd in
theorem step_bound (hj : j < r.k) (hs : Slope (10*q.setup.δ) κ)
    (hπ : 2*Real.pi*crossRadius r j ≤ 1) (hJ : 0 ≤ J)
    (ha : ∀ l, (supply P).real (m.active W φ p.i r B p.c p.kinetic
      (Readout.reference p) h.good.2.1.1 j l) ≤ J) :
    r.StepBound (m.track W φ q p r h) j (jumpSize q.setup κ*(2*4+1)^4*J) := by
  obtain ⟨b⟩ := edgeChange p.i m r B p.c h.good.2.1.1 j (matrixCube_of_upper p.symm p.cube)
    ht h.good hp (base_clipped p.i B p.c p.kinetic j h.hl h.hb
      (point_mass p.size.length p.mass)) hj hs hπ
  let x := r.logPoint (j+1)
  let e (k) := m.trackEntry W φ q p r h k x
  have h₁ := m.track_integrable W φ q p r h ht hp hd hj (r.arc_left _)
  have h₂ := m.track_integrable W φ q p r h ht hp hd hj.le (r.arc_right j)
  let μ := (Seed.product P : Measure (ℕ → Ω))
  have hr : radiusTime x = (crossRadius r j)^2 := by
    rw [radiusTime,show x = r.logPoint (j+1) from rfl,Mesh.logPoint,min_eq_left hj,
      Real.exp_log (Real.sqrt_pos.mpr (r.pos _))]
  have hz : (∫ z, (e (j+1) z - e j z).re ∂μ) =
      ∫ z, b.payment (m.data W φ p.i r j (restore W z)) ∂μ :=
    integral_congr_ae (.of_forall (m.jump_entry W φ q p r h b))
  have hreal : (∫ z, e (j+1) z - e j z ∂μ).re =
      ∫ z, (e (j+1) z - e j z).re ∂μ := (integral_re (h₁.sub h₂)).symm
  change |((radiusTime x:ℂ) * ∫ z, e (j+1) z ∂μ).re -
    ((radiusTime x:ℂ) * ∫ z, e j z ∂μ).re| ≤ _
  rw [← Complex.sub_re,← mul_sub,← integral_sub h₁ h₂,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hreal,hz,hr,abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact b.observed_first W φ hJ ha

end Critical.Shield.Method
