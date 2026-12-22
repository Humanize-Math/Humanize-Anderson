import Critical.ContactQuarterForms
import Critical.ContactQuarterDuo

/-! Contact observations of a prefix with no unused future noise. -/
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


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol



structure LocalKernel {j : ℕ} (K : Tape j → UnitTorus × UnitTorus → ℂ) (w A C c : ℝ) : Prop where
  meas : ∀ p, Measurable (fun z => K z p)
  size : ∀ z x v, w^4*‖K z (x,v)‖ ≤ C*Real.exp (-(c*(dist x v/w)))
  localize : ∀ {R : ℝ}, A*w ≤ R → ∀ {z t : Tape j} {x : UnitTorus}, matchOn j z t x R →
    ∀ v, w^4*‖K z (x,v) - K t (x,v)‖ ≤ C*Real.exp (-(c*(R/w)))

theorem quarter_locality (hprof : m.Profiles) :
    ∃ A C c : ℝ, 1 ≤ A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let j := u.k-1
      let w := Real.sqrt (time u.s)
      let y := m.tapeContact W φ q p r h ht hp hd u j
      m.padding φ p.i r j ≤ A*w ∧ LocalKernel (y.rawKernel (le_refl (1/4:ℝ))) w A C c := by
  obtain ⟨D,H,c,hD,hH,hc,hf⟩ := m.tape_forms W φ q (L := L) (B := B) hprof
  have hb : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨U,b,hU,hb',hs⟩ := Contact.quarter_decay (Ω := Bool) q.setup.beta hb
  obtain ⟨V,d,hV,hd',hv⟩ := Contact.quarter_comparison (Ω := Bool) q.setup.beta hb hH hc
  let A := max D (m.separation φ (L+1) B)
  refine ⟨A,U+V,min b d,hD.trans (le_max_left _ _),by positivity,by positivity,?_⟩
  filter_upwards [hf,small_sections q.setup.beta] with N hN hn
  intro p r h ht hp hd u j w y
  have hw : 0 < w := Real.sqrt_pos.mpr (time_pos u.s)
  have he : y.S = w^2 := (Real.sq_sqrt (time_pos u.s).le).symm
  obtain ⟨hu,hπ⟩ := hn _ u.short
  let hG := matrixCube_of_upper p.symm p.cube
  have hk := m.prepared_tape W φ q p r h ht hp hd u j
  refine ⟨(m.prior_padding W φ q p r h u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le),y.raw_measurable _,?_,?_⟩
  · intro z x v
    let f := fun _ : Bool => z
    have hh := hs hw hu hπ hG (y.duo f) true rfl he (hk z) x v
    rw [y.duo_read] at hh
    dsimp only [f] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ w^4)).trans ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 4 hw.ne'),neg_mul]
    exact mul_le_mul (le_add_of_nonneg_right hV.le) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))))
      (Real.exp_pos _).le (by positivity)
  · intro R hr z t x hx v
    have hr' := (mul_le_mul_of_nonneg_right (le_max_left D (m.separation φ (L+1) B)) hw.le).trans hr
    have h₀ := (mul_pos (zero_lt_one.trans_le hD) hw).le.trans hr'
    let f := fun a : Bool => if a then z else t
    have hj := hv hw hu hπ hG (y.duo f) rfl he true false (hk z) (hk t) h₀
      (hN p r h ht hp hd u hr' hx) (z := v)
    rw [y.duo_read,y.duo_read] at hj
    refine hj.trans ?_
    exact mul_le_mul (le_add_of_nonneg_left hU) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))))
      (Real.exp_pos _).le (by positivity)

end Critical.Shield.Method
