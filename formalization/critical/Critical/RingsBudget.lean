import Critical.RingsScalar
import Critical.RingsGap

/-! Sum the cutoff estimate over every marked cell, and all smaller
insertions. Only the collars contribute a non-small coefficient. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {R K α d L : ℝ} {j : ℕ}

namespace Layered
variable (h : Layered A M n j) (p : Patch R K) (u : UnitTorusDomain)
  (b : ∀ i, Gate (p.center i) s B)
  (hb : ∀ z : UnitTorus, ∀ {s : ℝ}, 0 < s → 9*s ≤ 1 → Nonempty (Gate z s B))
  (hs : 0 < s) (hR : R ≤ 1) (hr : 32768*s ≤ R)
  (hM : 0 ≤ M) (hn : 1 ≤ n) (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : α ≤ 1/2)
  (ih : ∀ r : ℝ, 2*s ≤ r → r ≤ R → p.total u r ≤ L*(r/R)^α)

include hb hs hR hr hM hn hK hL ha ih

theorem single (l : ℕ) :
    h.cost p b u l ≤ loss B M n*(L*(s/R)^α) +
      (far M*K*‖(u:UnitTorusL2)‖^2)*(s/R)^2 := by
  have hp := h.positive l
  have hr' : 0 < R := by linarith only [hs,hr]
  have hn' := zero_lt_one.trans_le hn
  rcases le_or_gt (32768*max s (Real.sqrt (h.times l))) R with h₁|h₁
  · have hm : 0 < max s (Real.sqrt (h.times l)) := hs.trans_le (le_max_left _ _)
    have h₀ : 9*(256*max s (Real.sqrt (h.times l))) ≤ 1 := by
      linarith only [hm,h₁,hR]
    let e := fun i => (hb (p.center i) (by positivity) h₀).some
    refine (h.cost_near p b u hs hM hn' l e).trans
      (le_add_of_le_of_nonneg ?_ (by unfold far; positivity))
    have hj := ih _ (by linarith only [hs,le_max_left s (Real.sqrt (h.times l))]) h₁
    refine (mul_le_mul_of_nonneg_left hj
      (le_min (div_nonneg (fee_nn _ hM) (sq_nonneg _)) (by positivity))).trans ?_
    rw [mul_left_comm,mul_left_comm (loss _ _ _) L]
    exact mul_le_mul_of_nonneg_left (weighted hs hr' hM hn hp ha) hL
  have hc := loss_nn (B:=B) hM hn'.le
  refine (h.cost_far p b u hK (by linarith only [hr,hs]) l).trans
    (le_add_of_nonneg_of_le (by positivity) ?_)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (remote hs hr' hM hp hr h₁) hK) (sq_nonneg _)).trans_eq ?_
  ring

include h in
theorem budget (hw : R ≤ w) (hs' : D*s ≤ R) (hg : Tight A w d D) :
    d*p.total u s ≤
      24*B^2*(p.total u (128*s)-p.total u s) +
        ((j:ℝ)*loss B M n)*(L*(s/R)^α) +
        (R^2*K*‖A u‖*‖(u:UnitTorusL2)‖ + j*far M*K*‖(u:UnitTorusL2)‖^2)*(s/R)^2 := by
  let c : ∀ i, Gate (p.center i) s B := fun i =>
    (hb (p.center i) hs (by linarith only [hr,hR,hs])).some
  have hx := p.tests c hK (by linarith only [hr,hs]) u (A u)
  have he (i) (_ : i ∈ p.I) : d*mass (p.center i) s u ≤
      s^2*defect A (c i).p.cut u +
      s^2*|(⟪A u,((c i).p.cut ((c i).p.cut u):UnitTorusL2)⟫_ℂ).re| := by
    refine (hg hs (hs'.trans hw) (c i) u).trans ?_
    rw [defect,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sub_add,le_sub_iff_add_le,add_le_iff_nonpos_right]
    exact sub_nonpos.mpr (le_abs_self _)
  have h₁ := Finset.sum_le_sum he
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h₁
  have h₂ := h.account_total p c u hs
  rw [← Finset.mul_sum] at h₂
  have h₃ := Finset.sum_le_sum (s := Finset.range j) (fun l _ =>
    h.single p u c hb hs hR hr hM hn hK hL ha ih l)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hx (sq_nonneg s)
  refine (h₁.trans (add_le_add (h₂.trans (add_le_add le_rfl h₃)) h₄)).trans_eq ?_
  have hpos : 0 < R := by linarith only [hr,hs]
  field_simp
  ring

end Layered
end Critical.Shield.Rings
