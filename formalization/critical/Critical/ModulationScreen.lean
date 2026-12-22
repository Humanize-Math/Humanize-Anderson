import Critical.ModulationBefore

/-! The commutator constant of the screened inverse grows only
polynomially in the ratio of the two squared radii. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance modScreenedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modScreenedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

open Charge

def screenFactor (q : Plan β) (L B : ℝ) :=
  1024 + β⁻¹ + 8000000*q.setup.potential*(8*(L+1+B+1)*Real.exp 2)

theorem screen_factor {t : ℝ} (hl : 0 ≤ L+1) (hb : 0 < B) (hu : p.i.ε^2 ≤ t) :
    let F := screenFactor q L B
    let d := F*(t/p.i.ε^2)
    1024 ≤ F ∧ 1024 ≤ d ∧ β⁻¹ ≤ d ∧
      8000000*(q.setup.potential/micro (L+1) B p.i) ≤ d/t := by
  intro F d
  let c := 8000000*q.setup.potential*(8*(L+1+B+1)*Real.exp 2)
  have he : F = 1024 + β⁻¹ + c := rfl
  have hp := q.setup.bound
  have hβ := q.beta
  have hc : 0 ≤ c := by unfold c; positivity
  have hf : 1024 ≤ F := by linarith only [he,hc,inv_nonneg.mpr hβ.le]
  have hi := sq_pos_of_pos p.i.positive
  have ht := hi.trans_le hu
  have hd : F ≤ d := le_mul_of_one_le_right (by linarith only [hf]) ((one_le_div hi).mpr hu)
  refine ⟨hf,hf.trans hd,le_trans (by linarith only [he,hc]) hd,?_⟩
  have hh := mul_le_mul_of_nonneg_left (micro_compare hl hb p.i)
    (show 0 ≤ 8000000*q.setup.potential by positivity)
  calc
    _ = 8000000*q.setup.potential*(1/micro (L+1) B p.i) := by ring
    _ ≤ _ := hh
    _ = c/p.i.ε^2 := by unfold c;ring
    _ ≤ F/p.i.ε^2 := div_le_div_of_nonneg_right
      (by linarith only [he,inv_nonneg.mpr hβ.le]) hi.le
    _ = d/t := by unfold d;field_simp;ring

theorem reached_screen (hn : 1 ≤ N)
    (hu : p.i.ε^2 ≤ RealAxis.HeatSymbol.time u.s)
    (hx : (RealAxis.HeatSymbol.time u.s)^2/p.i.ε^4 ≤ N^(1/8:ℝ))
    (k : Grid 4) (hk : squareSum (periodicFrequency 1 k) ≤ 128) (z : ℕ → Ω) :
    let y := m.physicalContact W φ q p r h u ht hp hd
    let D := screenFactor q L B*(y.S/p.i.ε^2)
    SmoothAt (shift k) (y.G z) (Real.sqrt y.S) (400*D^9*y.S) := by
  intro y D
  obtain ⟨_,hD,hβ,hc⟩ := screen_factor q p h.hl h.hb hu
  change 1024 ≤ D at hD
  have hy := y.positive
  have hw := Real.sqrt_pos.mpr hy
  have hu' : Real.sqrt y.S ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow];exact u.short.trans ((r.stop.symm.trans_le (r.unit r.k le_rfl)))⟩
  have hj := before_last q p r hd u hn hx
  obtain ⟨b⟩ := Seed.cover hw
  obtain ⟨hl,hr⟩ := frozen_steps y z
  refine resolvent hl hr (by linarith only [hD] : 1 ≤ D) hy hw.le
    (short_bound k y (matrixCube_of_upper p.symm p.cube) rfl hk hD) ?_ ?_
  · have hb : ‖y.bare z‖ ≤ q.setup.potential/micro (L+1) B p.i := by
      rw [Contact.bare,norm_neg]
      exact m.reached_uniform W φ q p r h ht hp u.stop z
    have hs := smooth_local k (b := b) hk hw hu' le_rfl hb (fun j f hf => by
      have hh := m.reached_inside W φ q p r h u hj z (b.center j) f hf
      rw [Contact.bare,ContinuousLinearMap.neg_apply]
      simpa only [neg_one_smul] using hh.smul (-1))
    exact ⟨hs.zero.trans hc,hs.one.trans (mul_le_mul_of_nonneg_left hc hw.le),
      hs.two.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))⟩
  · rw [mul_comm D]
    exact (y.solve z).choose_spec.2.trans ((div_eq_mul_inv _ _).trans_le
      (mul_le_mul_of_nonneg_left hβ hy.le))

end Critical.Shield.Method
