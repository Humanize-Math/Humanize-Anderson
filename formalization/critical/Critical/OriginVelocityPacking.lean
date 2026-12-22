import Critical.ResidualTotal

/-! A fixed localization range allows an extra error for rare
global exceptional sets. Only nearby quadruples pay the full cost. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovPackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovPackTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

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



structure AtRange (P : ProbabilityMeasure Ω) (p : Seed.Cover w)
    (X : Fin p.n → Fin p.n → Ω → ℂ) (M E L : ℝ) : Prop where
  lower : 0 < w
  upper : w ≤ 1
  cost : 0 ≤ M
  ext : 0 ≤ E
  distance : 0 < L
  moment : ∀ i j, RMS P (X i j) (w^2*M)
  far : ∀ i j, L*w ≤ dist (p.center i) (p.center j) →
    RMS P (X i j) (w^2*E)
  localize : ∀ i j k l, dist (p.center i) (p.center j) ≤ L*w →
    dist (p.center k) (p.center l) ≤ L*w → 32*(L*w) ≤ dist (p.center i) (p.center k) →
    ∃ U V : Ω → ℂ, IndepFun U V (P : Measure Ω) ∧
      RMS P (fun z => X i j z-U z) (w^2*E) ∧
      RMS P (fun z => X k l z-V z) (w^2*E)

variable {Z₀ : Fin p₀.n → Fin p₀.n → Ω → ℂ}


theorem AtRange.large (h : AtRange P p₀ Z₀ M₀ E L) (i j k l : Fin p₀.n)
    (hr : 32*L*w ≤ span (p₀.center i) (p₀.center j) (p₀.center k) (p₀.center l)) :
    ‖covar P (Z₀ i j) (Z₀ k l)‖ ≤ w^4*(12*M₀*E) := by
  let R := L*w
  have hw := h.lower
  have hm := h.cost
  have he := h.ext
  have hl := h.distance
  have hb : 0 ≤ w^2*M₀*(w^2*E) := by positivity
  by_cases hi : R ≤ dist (p₀.center i) (p₀.center j)
  · refine ((h.far i j hi).cov (h.moment k l)).trans ?_
    linarith only [hb]
  by_cases hk : R ≤ dist (p₀.center k) (p₀.center l)
  · refine ((h.moment i j).cov (h.far k l hk)).trans ?_
    linarith only [hb]
  have hd : 32*R ≤ dist (p₀.center i) (p₀.center k) := by
    have hx : max (dist (p₀.center i) (p₀.center j)) (dist (p₀.center k) (p₀.center l)) < 32*R :=
      (max_lt (not_le.mp hi) (not_le.mp hk)).trans (lt_mul_of_one_lt_left (mul_pos hl hw)
        (by norm_num))
    rw [mul_assoc] at hr
    exact (le_max_iff.mp hr).resolve_left (not_le.mpr hx)
  obtain ⟨_,_,hi',hx,hy⟩ := h.localize i j k l (not_le.mp hi).le (not_le.mp hk).le hd
  exact (approximate (h.moment i j) (h.moment k l) hx hy hi').trans_eq (by ring)

theorem AtRange.total (h : AtRange P p₀ Z₀ M₀ E L)
    (hx : ∀ z, X z = ∑ i, ∑ j, Z₀ i j z) :
    (∫ z, ‖centeredRead P X z‖^2 ∂μ) ≤
      12*M₀^2*(row (32*L) 1)^3 + 12*M₀*E*(w^12)⁻¹ := by
  let F (a : Fin p₀.n × Fin p₀.n) := Z₀ a.1 a.2
  have hw := h.lower
  have hm := h.cost
  have he := h.ext
  have hl := h.distance
  have ht (z) : X z = ∑ a, F a z := by rw [Fintype.sum_prod_type]; exact hx z
  let g (i j) := ‖covar P (F i) (F j)‖ - w^4*(12*M₀*E)
  have hc : (∑ i, ∑ j, g i j) ≤ 12*M₀^2*(row (32*L) 1)^3 := by
    refine full_sum p₀ hw h.upper (by positivity) zero_lt_one (by positivity) _ ?_
    intro i j k l
    by_cases hs : span (p₀.center i) (p₀.center j) (p₀.center k) (p₀.center l) < 32*L*w
    · refine (sub_le_self _ (by positivity : 0 ≤ w^4*(12*M₀*E))).trans ?_
      refine ((h.moment i j).cov (h.moment k l)).trans
        (le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ w^4*(12*M₀^2))
          (span_short hs)))
      linarith only [show 0 ≤ w^4*M₀^2 by positivity]
    · refine (sub_nonpos.mpr (h.large i j k l (not_lt.mp hs))).trans ?_
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (edge_nn _ _ _ _ _)
        (edge_nn _ _ _ _ _)) (edge_nn _ _ _ _ _))
  have hs : (∑ _ : Fin p₀.n × Fin p₀.n, ∑ _ : Fin p₀.n × Fin p₀.n, w^4*(12*M₀*E)) ≤
      12*M₀*E*(w^12)⁻¹ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul]
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring))
      (mul_le_of_le_one_left (by positivity : 0 ≤ 12*M₀*E)
        (pow_le_one₀ (by positivity) (p₀.number hw h.upper) (n:=4)))
  refine (square_sum (L := F) (fun a => h.moment a.1 a.2) ht).trans ?_
  simp only [g,Finset.sum_sub_distrib] at hc
  exact (sub_le_iff_le_add.mp hc).trans (add_le_add le_rfl hs)

end Residual

end Critical.Trajectory.FirstContact.Outer
