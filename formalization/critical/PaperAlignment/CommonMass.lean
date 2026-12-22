import PaperAlignment.CommonSigned

/-! Displacement in Lemma mass. No sweep comparison is needed for
this part. The scalar cap controls the coefficient of the signed mass
term, with a uniform lower bound for all sufficiently large lengths. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


variable {A : ℝ} {x' : Trajectory.Body}

theorem shift_price (q : Plan β) (hm : 0 < M) (hq : M⁻¹ ≤ D) :
    Real.exp (-(β*M)/60) ≤ (60/β)*D := by
  have hb := q.beta
  rw [neg_div,Real.exp_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity))
  rw [show (60/β)*M⁻¹ = (β*M/60)⁻¹ by field_simp]
  exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
    (by linarith only [Real.add_one_le_exp (β*M/60)])

theorem shift_small (hA : 0 < A) (hn : 256*A ≤ M) (hm : 0 < M)
    (hx : Trajectory.Body.Safe β J M x) : A*x.2.1^2 ≤ 1/4 := by
  have hu := pow_le_pow_left₀ (Real.pi_pos.le.trans hx.strength.1) hx.strength.2 2
  rw [mul_pow,Real.sq_sqrt hm.le] at hu
  have hv : x.2.1^2*M ≤ 64 := hu.trans ((pow_le_pow_left₀ (by positivity)
    (show 2*Real.pi ≤ 8 by linarith only [Real.pi_le_four]) 2).trans (by norm_num))
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hv hA.le,hn]

theorem signed_displacement (q : Plan β) (hy : Solution a i t y) (hz : Solution b j t z)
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

theorem ordered_displacement (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {U J' : ℝ}
    (hA : 0 < A) (ha : A ≤ U) (hj : J ≤ J')
    (hv : ∀ᶠ M in atTop, Available W φ m B J' U M) :
    ∀ᶠ M in atTop, ∀ {x x' : Trajectory.Body} {a b : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
      x'.1 ≤ x.1 → StripChoice W φ m B M x a → StripChoice W φ m B M x' b →
      Face a t i → Face b t j → t ≤ -β*M →
      StrictPrefix a P i t A → StrictPrefix b P j t A →
      x.1 - x'.1 ≤ (4*A+120/β)*x.2.1^2*((Real.exp t)^2)⁻¹ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  filter_upwards [signed_shift P q,eventually_ge_atTop (N+1),
    eventually_ge_atTop (256*A)] with M h hm hn
  have hv (l : ℝ) (hl : M-1 ≤ l) := hN l (by linarith only [hm,hl])
  obtain ⟨g⟩ := (hv M (by linarith only)).actual
  intro x x' a b t i j hx hx' he ho h₁ h₂ hi hj' ht hc hc'
  obtain ⟨n,y,sa,_,hy,_,hu,_⟩ :=
    h₁.control hv (safe_extend hx hj) hi ht (strict_extend hc ha)
  obtain ⟨n',z,sb,pb,hz,_,_,_⟩ :=
    h₂.control hv (safe_extend hx' hj) hj' ht (strict_extend hc' ha)
  have hD := h₁.offset h₂ g hx hx' he
  rw [← neg_sub x.1 x'.1] at hD
  have hq : M⁻¹ ≤ x.2.1^2 :=
    (variance_lower g x).trans_eq (congrArg (·^2) (values g.pos x hx.toInside).2.1)
  have hb := hc i le_rfl t hi.inside le_rfl
  have hb' := hc' j le_rfl t hj'.inside le_rfl
  rw [h₁.variance hx g] at hb
  rw [h₂.variance hx' g,← he] at hb'
  exact signed_displacement q hy hz (sub_nonneg.mpr ho) g.pos hq
    (shift_small hA hn g.pos hx) hb.le hb'.le (h sa sb hD (sub_nonneg.mpr ho) hj' pb hy hz hu)

end Critical.Shield.Reset
