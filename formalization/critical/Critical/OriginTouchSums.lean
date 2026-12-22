import Critical.OriginTouchPair

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchSumsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchSumsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {Z₀ : Fin p₀.n → Fin p₀.n → Ω → ℂ}

theorem finite_rms {I₀ : Type} (s : Finset I₀) {F : I₀ → Ω → ℂ} {c : I₀ → ℝ}
    (h : ∀ i, RMS P (F i) (c i)) : RMS P (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact RMS.of_bound measurable_const le_rfl (by simp)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem single_edge (h : Separated P p₀ Z₀ M₀ E D κ) (hl : 32*D ≤ L)
    (he : E*Real.exp (-(κ/64)*L) ≤ M₀) (i j : Fin p₀.n) :
    RMS P (Z₀ i j) (w^2*M₀*edge w L κ (p₀.center i) (p₀.center j)) := by
  have hw := h.lower
  have hd := h.distance
  have hm := h.cost
  have hk := h.decay
  have hh : 0 < L := lt_of_lt_of_le (by positivity) hl
  obtain hx | hx := lt_or_ge (dist (p₀.center i) (p₀.center j)) (L*w)
  · exact (h.moment i j).weaken (le_mul_of_one_le_right (by positivity) (edge_short hx))
  set R := dist (p₀.center i) (p₀.center j)
  have hr := (le_div_iff₀ hw).mpr hx
  have ht := mul_le_mul_of_nonneg_left hr hk.le
  refine (h.far i j R ((mul_le_mul_of_nonneg_right
    (by linarith only [hd,hl] : D ≤ L) hw.le).trans hx) le_rfl).weaken ?_
  have hi : Real.exp (-(κ*(R/w))) ≤
      Real.exp (-(κ/64)*L)*Real.exp (-(κ/192)*(R/w)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [ht,mul_pos hk hh]
  rw [mul_assoc (w^2),mul_assoc (w^2)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hi h.ext).trans ?_)
    (sq_nonneg _)
  rw [← mul_assoc]
  exact mul_le_mul he (edge_decay _ _ _ _ _) (Real.exp_pos _).le hm

theorem plain_sum (h : Separated P p₀ Z₀ M₀ E D κ) (hl : 32*D ≤ L)
    (he : E*Real.exp (-(κ/64)*L) ≤ M₀)
    (hx : ∀ z, X z = ∑ i, ∑ j, Z₀ i j z) : RMS P X (M₀*row L κ/w^2) := by
  have hw := h.lower
  have hu := h.upper
  have hd := h.distance
  have hm := h.cost
  have hk := h.decay
  have hr := row_nn L κ
  have hh : 0 < L := lt_of_lt_of_le (by positivity) hl
  rw [funext hx]
  refine (finite_rms Finset.univ (fun i => finite_rms Finset.univ
    (single_edge h hl he i))).weaken ?_
  refine (Finset.sum_le_sum (fun i _ => show (∑ j, w^2*M₀*edge w L κ
      (p₀.center i) (p₀.center j)) ≤ w^2*M₀*row L κ from by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row_bound p₀ hw hu hh hk _) (by positivity))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_div_iff₀
    (sq_pos_of_pos hw)]
  exact le_trans (le_of_eq (by ring)) (mul_le_of_le_one_left
    (mul_nonneg hm hr) (p₀.number hw hu))

theorem summed (h : Separated P p₀ Z₀ M₀ E D κ) (hl : 32*D ≤ L)
    (he : E*Real.exp (-(κ/64)*L) ≤ M₀)
    (hx : ∀ z, X z = ∑ i, ∑ j, Z₀ i j z)
    (hv : 0 ≤ V) (hb : 12*M₀^2*row L κ^3 ≤ V^2) :
    RMS P X (V/w^2) ∧ RMS P (centeredRead P X) V := by
  have hm := h.cost
  have ht := (plain_sum h hl he hx).center
  have hd := h.distance
  have hh : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hr : 1 ≤ row L κ := by
    exact (one_le_pow₀ (by linarith only [hh] : 1 ≤ 2*L+1)).trans
      (le_add_of_nonneg_right (tsum_nonneg fun _ => by unfold shell;positivity))
  refine ⟨(plain_sum h hl he hx).weaken (div_le_div_of_nonneg_right ?_ (sq_nonneg _)),
    ht.meas,hv,ht.energy.nn,ht.energy.meas,ht.energy.int,(h.total hl he hx).trans hb⟩
  apply le_of_sq_le_sq _ hv
  rw [mul_pow]
  exact (mul_le_mul (by linarith only [sq_nonneg M₀] : M₀^2 ≤ 12*M₀^2)
    (pow_le_pow_right₀ hr (show 2 ≤ 3 by decide)) (sq_nonneg _) (by positivity)).trans hb
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

