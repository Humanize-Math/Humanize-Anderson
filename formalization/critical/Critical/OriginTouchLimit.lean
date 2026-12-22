import Critical.OriginTouchCosts

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchLimitTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

/-- A fourth-moment estimate uniform in the secant parameter turns
samplewise differentiation along sequences into mean-square differentiation. -/
theorem square_limit {F : ℝ → Ω → ℂ} {good : ℝ → Prop}
    (hy : RMS P Y B) (ha : 0 < A)
    (hu : ∀ᶠ h : ℝ in 𝓝[≠] 0, good h ∧ Measurable (F h) ∧
      Modulation.Energy P (fun z => ‖F h z‖^2) C)
    (ht : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝[≠] 0) → (∀ n, good (t n)) →
      ∀ᵐ z ∂μ, Tendsto (fun n => F (t n) z) atTop (𝓝 (Y z))) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, RMS P (fun z => F h z-Y z) A := by
  by_contra hn
  have hh := (not_eventually.mp hn).and_eventually hu
  obtain ⟨t,ht₀,he⟩ := exists_seq_forall_of_frequently hh
  have hl := ht t ht₀ (fun n => (he n).2.1)
  have hm n := (he n).2.2.1
  have hi n := (he n).2.2.2
  let R := (4*C^2+1)/A^2
  have hr : 0 < R := by unfold R;positivity
  let U z := 2*(R+‖Y z‖^2)
  have hp z : 0 ≤ U z := by unfold U;positivity
  have hui : Integrable U μ := ((integrable_const R).add hy.energy.int).const_mul _
  let M n z := ‖F (t n) z-Y z‖^2
  have mn n z : 0 ≤ M n z := sq_nonneg _
  have mm n : Measurable (M n) := ((hm n).sub hy.meas).norm.pow_const _
  let G n z := min (M n z) (U z)
  have gm n : Measurable (G n) :=
    (mm n).min (((hy.meas.norm.pow_const _).const_add R).const_mul _)
  have hd n : ∀ᵐ z ∂μ, ‖G n z‖ ≤ U z := by
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_min (mn n z) (hp z))]
    exact min_le_right _ _
  have hg n : Integrable (G n) μ := hui.mono' (gm n).aestronglyMeasurable (hd n)
  have hc : Tendsto (fun n => ∫ z, G n z ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _ : Ω, (0:ℝ) ∂μ) = 0 by simp]
    refine tendsto_integral_of_dominated_convergence U (fun n => (gm n).aestronglyMeasurable)
      hui hd ?_
    filter_upwards [hl] with z hz
    have hv := (((hz.sub (tendsto_const_nhds (x:=Y z))).norm.pow 2).min
      (tendsto_const_nhds (x:=U z)))
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),min_eq_left (hp z)]
      using (show Tendsto (fun n => G n z) atTop (𝓝 (min (‖Y z-Y z‖^2) (U z))) from hv)
  obtain ⟨n,hg'⟩ := (hc.eventually (ge_mem_nhds (half_pos (sq_pos_of_pos ha)))).exists
  apply (he n).1
  let H₀ z := G n z+(2/R)*(‖F (t n) z‖^2)^2
  have hin : Integrable H₀ μ := (hg n).add ((hi n).int.const_mul _)
  have hb (z) : M n z ≤ H₀ z := by
    unfold H₀ G
    by_cases h : ‖F (t n) z‖^2 ≤ R
    · have h₀ : M n z ≤ U z := by
        unfold M U
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
          (by linarith only [h,sq_nonneg (‖F (t n) z‖-‖Y z‖)])
      rw [min_eq_left h₀]
      exact le_add_of_nonneg_right (by positivity)
    have h₀ : 2*‖F (t n) z‖^2 ≤ 2/R*(‖F (t n) z‖^2)^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg ‖F (t n) z‖)]
    rw [← min_add_add_right]
    refine le_min (le_add_of_nonneg_right (by positivity)) ?_
    unfold M U
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by linarith only [hr,h₀,sq_nonneg (‖F (t n) z‖-‖Y z‖)])
  have hmi : Integrable (M n) μ := hin.mono' (mm n).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg (mn _ _)];exact hb z)
  refine ⟨(hm n).sub hy.meas,ha.le,fun _ => norm_nonneg _,((hm n).sub hy.meas).norm,hmi,
    (integral_mono hmi hin hb).trans ?_⟩
  unfold H₀
  rw [integral_add (hg _) ((hi _).int.const_mul _),integral_const_mul]
  have h₀ : 2/R*C^2 ≤ A^2/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    rw [show A^2/2*R=(4*C^2+1)/2 by unfold R;field_simp;ring]
    linarith
  linarith only [hg',h₀,mul_le_mul_of_nonneg_left (hi n).bound (by positivity : 0 ≤ 2/R)]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

