import PaperAlignment.WaveMixedNear

/-! Uniform spatial decay and dependence on nearby noise, at an arbitrary
section of the physical mesh. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveMixedTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

variable {H c : ℝ}



theorem mixed_copy {v : Contact Ξ β} (p : Reference v)
    (f : Bool → Ξ) (b : Bool) (u : Pair) :
    mixedRead (duplicate p f) (tip b) u = mixedRead p (f b) u := by
  have he : (duplicate p f).R (tip b) = p.R (f b) :=
    ((duplicate p f).inverse (tip b)).unique (p.inverse (f b))
  rw [mixedRead,he]
  rfl

open Stay.Source.EndpointKernel Cluster

variable (W φ q m) {L : ℝ}

theorem mixed_locality (hprof : m.Profiles) :
    ∃ A C c : ℝ, 1 ≤ A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let j := u.k-1
      let w := Real.sqrt (time u.s)
      let y := m.tapeContact W φ q p r h ht hp hd u j
      m.padding φ p.i r j ≤ A*w ∧ ∀ v : Reference y, ScaledKernel (mixedRead v) w A C c := by
  obtain ⟨D,H,c,hD,hH,hc,hf⟩ := m.tape_forms W φ q (L := L) (B := B) hprof
  obtain ⟨U,b,hU,hb',hs⟩ := mixed_decay (Ω := Bool) q.setup.beta
  obtain ⟨V,d,hV,hd',hv⟩ := mixed_local_samples (Ω := Bool) q.setup.beta hH hc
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
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le),?_⟩
  intro t₀
  refine ⟨mixed_meas t₀,?_,?_⟩
  · intro z x v
    let f := fun _ : Bool => z
    have hh := hs hw hu hπ hG (copy y f) (tip true) (duplicate t₀ f) rfl he (hk z) (x,v)
    rw [mixed_copy] at hh
    rw [neg_mul] at hh
    refine hh.trans ?_
    exact mul_le_mul (le_add_of_nonneg_right hV.le) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))))
      (Real.exp_pos _).le (by positivity)
  · intro R hr z t x hx v
    have hr' := (mul_le_mul_of_nonneg_right (le_max_left D (m.separation φ (L+1) B)) hw.le).trans hr
    have h₀ := (mul_pos (zero_lt_one.trans_le hD) hw).le.trans hr'
    let f := fun a : Bool => if a then z else t
    have hj := hv hw hu hπ hG (copy y f) (duplicate t₀ f) rfl he (tip true) (tip false) (hk z) (hk t) h₀
      (hN p r h ht hp hd u hr' hx) (z := v)
    rw [mixed_copy,mixed_copy] at hj
    refine hj.trans ?_
    exact mul_le_mul (le_add_of_nonneg_left hU) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))))
      (Real.exp_pos _).le (by positivity)
end Comparison
end Critical.Shield.Reset
