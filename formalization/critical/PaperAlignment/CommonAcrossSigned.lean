import PaperAlignment.CommonAcrossBounds

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossSignedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

theorem signed_across (P : ProbabilityMeasure Ω) (q q' : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {m' : Method q'.setup} {a : Course (Space Ω) m} {b : Course (Space Ω) m'} {n n' i j D t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → AcrossOffset a b (-D) → 0 ≤ D →
      Face b t j → Paid W b n' j → Solution a i t y → Solution b j t z →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      D * (1 + 2*y.base*(∫ w, Alarm.Kernel.constant y.field w ∂supply P)) ≤
        (∫ w, Alarm.Kernel.constant z.field w ∂supply P) -
        (∫ w, Alarm.Kernel.constant y.field w ∂supply P) + Real.exp (-(β*M)/60) := by
  filter_upwards [aggregate P q' (2/β)] with M h
  intro W m m' a b n n' i j D t y z sa sb he hd hj hb hy hz hu
  obtain ⟨F,hF,hg,hp⟩ := h sb hj.bound hb he.time hu
  have ha := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have hf (w) :
      D * (1 + 2*y.base*Alarm.Kernel.constant y.field w) ≤
        (Alarm.Kernel.constant z.field w - Alarm.Kernel.constant y.field w) + F w := by
    have hh : Alarm.Kernel.constant y.field w - Alarm.Kernel.constant z.field w ≤
        Energy b y.response j w - Energy a y.response i w := by
      have hh := y.upper_price z ha ht hy.unit w
      rw [hy.phase,hz.phase] at hh
      exact hh
    linarith only [hh,mul_le_mul_of_nonneg_left (response_lower hy w) hd,
      sa.increasing y.response i w,he.start y.response w,hg w]
  have hi := hy.integrable P
  have hk := hz.integrable P
  have hl : Integrable (fun w => 1 + 2*y.base*Alarm.Kernel.constant y.field w) (supply P) :=
    (integrable_const _).add (hi.const_mul _)
  have hu' := integral_mono (hl.const_mul D) ((hk.sub' hi).add hF) hf
  simp only [Pi.add_apply] at hu'
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,
    integral_add (hk.sub' hi) hF,integral_sub hk hi] at hu'
  exact hu'.trans (add_le_add le_rfl hp)


theorem displacement_across (q : Plan β) (hy : Solution a i t y) (hz : Solution b j t z)
    (hd : 0 ≤ D) (hc : 0 < M) {Q : ℝ} (hq : M⁻¹ ≤ Q)
    (hA : A*Q ≤ 1/4) (ha : |heightAt a P i t| ≤ A*Q) (hb : |heightAt b P j t| ≤ A*Q)
    (hu : D * (1 + 2*y.base*(∫ w, Alarm.Kernel.constant y.field w ∂supply P)) ≤
        (∫ w, Alarm.Kernel.constant z.field w ∂supply P) -
        (∫ w, Alarm.Kernel.constant y.field w ∂supply P) + Real.exp (-(β*M)/60)) :
    D ≤ (4*A+120/β)*Q*((Real.exp t)^2)⁻¹ := by
  let S := radiusTime t
  let Y := ∫ w, Alarm.Kernel.constant y.field w ∂supply P
  let Z := ∫ w, Alarm.Kernel.constant z.field w ∂supply P
  have hs : 0 < S := sq_pos_of_pos (Real.exp_pos _)
  have he : S = y.S := by unfold S; rw [← hy.time]; rfl
  have hbase : y.base ≤ S := by
    rw [he,y.base_eq]
    linarith only [Real.add_one_le_exp (-y.S)]
  rw [hy.scalar P] at ha
  rw [hz.scalar P] at hb
  have ha' : y.base*Y ≥ -(A*Q) := by
    have hh : |y.base*Y| ≤ A*Q := by
      change |S*Y| ≤ A*Q at ha
      rw [abs_mul,abs_of_pos hs] at ha
      rw [abs_mul,abs_of_pos y.base_pos]
      exact (mul_le_mul_of_nonneg_right hbase (abs_nonneg Y)).trans ha
    exact (abs_le.mp hh).1
  have hh : D*(1/2) ≤ Z-Y + Real.exp (-(β*M)/60) :=
    (mul_le_mul_of_nonneg_left
      (show 1/2 ≤ 1 + 2*y.base*Y by linarith only [ha',hA]) hd).trans hu
  have hp := (mul_le_of_le_one_left (Real.exp_pos (-(β*M)/60)).le hy.radius).trans
    (shift_price q hc hq)
  rw [← div_eq_mul_inv,show 120/β = 2*(60/β) by ring]
  apply (le_div_iff₀ hs).mpr
  change |S*Y| ≤ A*Q at ha
  change |S*Z| ≤ A*Q at hb
  change S * Real.exp (-(β*M)/60) ≤ _ at hp
  change D*S ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh hs.le,hp,(abs_le.mp ha).1,(abs_le.mp hb).2]


end Critical.Shield.Reset
