import Critical.ClockWickDirection

/-! The projected one-slot transport bound controls every entry of the kinetic derivative. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




theorem stationary_velocity (h : b.p.Origin W φ L B) (hmv : MovingProbes m)
    (hj : j ≤ r.k) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (u : ℝ) :
    Force.Stationary μ₀ (r.velocity j t) u := by
  obtain ⟨_,hb⟩ := h.born
  obtain ⟨hl,hu⟩ := r.smooth_times hj ht
  obtain ⟨T,hm,he,hT⟩ := hb.smooth_tape hmv ((hj.trans r.prior).trans_lt b.inside)
    hl hu (r.experiment h hj ht)
  refine Force.tape_stationary W φ b.p.i m b.p.r j
    (fun z => T z * connector b.p.a t * T z) ?_ ?_ ?_ u
  · intro f
    exact measurable_operator_apply_random _ hm
      ((connector b.p.a t).measurable.comp (hm f))
  · intro z
    rw [Visit.Retained.velocity,he]
  · intro a t f
    simp only [ContinuousLinearMap.mul_apply,hT,shift_connector]

theorem limited_velocity (h : b.p.Origin W φ L B)
    (hj : j ≤ r.k) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Limited (fun _ : Fin 1 => r.velocity j t) := by
  have hi := r.inputs h hj ht
  obtain ⟨A,hA⟩ := hi.derivative.bound
  refine ⟨?_,|A|,abs_nonneg _,fun _ z => (hA z).trans (le_abs_self _)⟩
  intro _ f
  simp only [hi.split,ContinuousLinearMap.mul_apply]
  exact measurable_operator_apply_random _ hi.measurable
    ((connector b.p.a t).measurable.comp (hi.measurable f))

theorem kinetic_matrix_bound {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ k, TwoLoop.Physical.L r j (-k) t = TwoLoop.Physical.L r j k t)
    (hh : ∀ i l, |TwoLoop.Physical.L r j 0 t - TwoLoop.Physical.L r j (direction i l) t| ≤ D) :
    ∀ i k, |kineticSpeed r j t i k| ≤ 2*D := by
  have hd' (i l) : |diff (fun k => TwoLoop.Physical.L r j k t) i l| ≤ D := by
    simp only [TwoLoop.Physical.diff,he,add_self_div_two,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
    exact (div_le_self (abs_nonneg _) unit_range.1).trans (hh i l)
  intro i k
  have h₀ := hd' i k
  have h₁ := hd' i i
  have h₂ := hd' k k
  simp only [kineticSpeed,matrix,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · linarith only [h₁,hd]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,hd]

theorem kinetic_due :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : Visit (law P : Measure (Space Ω)) scope}
      {r : b.Retained} {j : ℕ} {t : ℝ},
      b.p.Origin W φ L B → MovingProbes m → j ≤ r.k →
      t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      t < 0 → 2*Real.pi*Real.exp t ≤ 1 →
      ∀ i l, |kineticSpeed r j t i l| ≤ C * Force.Mean.due μ₀ (r.field j t) t 0 := by
  obtain ⟨C,hC,hc⟩ := direction_test
  obtain ⟨A,hA,ha⟩ := Force.Mean.transport
  refine ⟨2*C*A,by positivity,?_⟩
  intro b r j t ho hm hj ht h₀ hπ i l
  obtain ⟨G,hG,_,he⟩ := ho.reference j
  have h := r.inputs ho hj ht
  have hl := limited_velocity ho hj ht
  have hs := stationary_velocity ho hm hj ht
  have hr := real_field ho hj ht
  have hv := Force.Mean.velocity_real h hG he hr
  have hb (k) : TwoLoop.Physical.L r j (-k) t = TwoLoop.Physical.L r j k t := by
    apply integral_congr_ae
    filter_upwards with z
    change (⟪torusOperatorMode 1 (-k),r.velocity j t z (torusOperatorMode 1 (-k))⟫_ℂ).re =
      (⟪torusOperatorMode 1 k,r.velocity j t z (torusOperatorMode 1 k)⟫_ℂ).re
    rw [← unitTorusL2Conjugation_mode,← hv,inner_unitTorusL2Conjugation,Complex.conj_re]
  have hp := ha hG he h₀ (Real.exp_le_one_iff.mpr h₀.le) hπ h hr
    (r.stationary ho hm hj ht) (hs t) hl
  have hd := hc hl (hs 0) (Force.Mean.velocity_symm h)
  refine (kinetic_matrix_bound (mul_nonneg hC (Force.Mean.price_nonneg _ _ _)) hb hd i l).trans ?_
  rw [mul_assoc (2*C),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hC) zero_le_two

end Critical.Shield.Method
