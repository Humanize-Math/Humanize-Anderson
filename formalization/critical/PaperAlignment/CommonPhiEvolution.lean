import PaperAlignment.CommonPhiSpectral

/-! The gap induction uses the anisotropic heat at every step and the
same stopping-scale alternatives as the original mesh. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiEvolutionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {σ t n : ℝ}

open Screen Stay.Source
variable {s δ : ℝ} {M : KineticMatrix}

def close (h : matrixCube M (1/8)) (b : Change t) (δ : ℝ) :=
  16*‖heatAt M h b.σ - b.Φ‖^2 ≤ δ

variable {h : matrixCube M (1/8)} {F H : Form} (b : Change t)
theorem retain (he : close h b δ) (u : UnitTorusL2)
    (hw : δ*‖u‖^2 ≤ ‖heatAt M h b.σ u‖^2) :
    δ/4*‖u‖^2 ≤ ‖b.Φ u‖^2 := by
  let P := heatAt M h b.σ
  have hh : ‖P u‖ ≤ ‖P - b.Φ‖*‖u‖ + ‖b.Φ u‖ :=
    (show ‖P u‖ ≤ ‖(P-b.Φ) u‖ + ‖b.Φ u‖ by
      simpa only [ContinuousLinearMap.sub_apply,sub_add_cancel] using
        norm_add_le ((P-b.Φ) u) (b.Φ u)).trans (add_le_add ((P-b.Φ).le_opNorm u) le_rfl)
  have he' : 16*‖P - b.Φ‖^2 ≤ δ := he
  change δ*‖u‖^2 ≤ ‖P u‖^2 at hw
  have hh' := hw.trans (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  nlinarith only [hh',mul_le_mul_of_nonneg_right he' (sq_nonneg ‖u‖),
    sq_nonneg (‖P-b.Φ‖*‖u‖ - ‖b.Φ u‖),sq_nonneg ‖b.Φ u‖]

theorem detect (hs : 0 < s) (hsep : 20*s ≤ t) (hd : 0 < δ)
    (he : close h b δ) (hσ : 128*b.σ ≤ δ*s) (hg : Lower (matrixHeat M h) H s (3*δ)) (hm : ∀ u, H u ≤ F u)
    (u : UnitTorusDomain) (hu : level (matrixHeat M h) F t u < 5*δ/t*mass u) :
    δ/4*mass u ≤ ‖b.Φ u‖^2 := by
  have ht : 0 < t := by linarith
  have hx := hg u
  have hq : H u ≤ 5*δ/t*mass u :=
    (hm u).trans ((le_add_of_nonneg_right (corr_pos (matrixHeat M h) ht (u:UnitTorusL2))).trans hu.le)
  have hc : s*(5*δ/t) ≤ δ/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ ht (by norm_num : (0:ℝ) < 4)]
    nlinarith only [mul_le_mul_of_nonneg_right hsep hd.le]
  have hg := mul_le_mul_of_nonneg_left hx hs.le
  rw [← mul_assoc, mul_div_cancel₀ _ hs.ne'] at hg
  have hq' := (mul_le_mul_of_nonneg_left hq hs.le).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hc (mass_nn _)))
  unfold level at hg
  unfold mass at hg hq' ⊢
  apply retain b he
  linarith only [hg,hq',see_low h hs hd b.pos hσ (u:UnitTorusL2),
    mul_nonneg hd.le (sq_nonneg ‖(u:UnitTorusL2)‖)]

structure Evolution (hG : matrixCube M (1/8)) (B : ℕ → Form) (t : ℕ → ℝ)
    (δ : ℝ) (last : ℕ) where
  L : ℝ
  hd : 0 < δ
  small : δ ≤ 1/4
  ht : ∀ i, 0 < t i
  initial : Lower (matrixHeat M hG) (B 0) (t 0) (3*δ)
  kinetic : ∀ u : UnitTorusDomain,
    1/2*(⟪bareDomainOperator 1 u,(u:UnitTorusL2)⟫_ℂ).re - L*mass u ≤ B 0 u
  change : ∀ i, Change (t (i+1))
  close : ∀ i < last, close hG (change i) δ
  times : ∀ i < last, t i ≤ t (i+1) ∧ t (i+1) ≤ (1+δ/2)*t i
  update : ∀ i < last, B (i+1) = (change i).add (B i)
  split : ∀ i < last, Lower (matrixHeat M hG) (B i) (t (i+1)) δ → (change i).Localized (matrixHeat M hG) (B i) δ
  earlier : ∀ i < last,
    (∃ k ≤ i, 20*t k ≤ t (i+1) ∧ 128*(change i).σ ≤ δ*t k) ∨
    8*(change i).σ*(5*δ/t (i+1)+L) ≤ 1

namespace Evolution
variable {B : ℕ → Form} {t : ℕ → ℝ} {last : ℕ} (e : Evolution h B t δ last)
include e

theorem increase {k i : ℕ} (h : k ≤ i) (hi : i ≤ last) (u : UnitTorusDomain) : B k u ≤ B i u := by
  induction h with
  | refl => exact le_rfl
  | @step i hk ih =>
    rw [e.update i hi]
    exact (ih (Nat.le_of_succ_le hi)).trans ((e.change i).increase (e.ht _) _ _)

theorem post (i : ℕ) (hi : i ≤ last) : Lower (matrixHeat M h) (B i) (t i) (3*δ) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact e.initial
    | succ i =>
      have hd := (ih i (Nat.lt_succ_self _) (Nat.le_of_succ_le hi)).drift
        e.hd (e.ht i) (e.times i hi).1 (e.times i hi).2
      rw [e.update i hi]
      refine (e.change i).restore (e.ht _) e.hd hd (e.split i hi hd) ?_
      rcases e.earlier i hi with ⟨k,hk,hks,hσ⟩ | hσ
      · exact detect (e.change i) (e.ht k) hks e.hd (e.close i hi) hσ (ih k (Nat.lt_succ_of_le hk)
          (hk.trans (Nat.le_of_succ_le hi))) (e.increase hk (Nat.le_of_succ_le hi))
      · intro u hu
        have hq := (e.kinetic u).trans ((e.increase (Nat.zero_le i) (Nat.le_of_succ_le hi) u).trans
          (le_add_of_nonneg_right (corr_pos (matrixHeat M h) (e.ht (i+1)) (u:UnitTorusL2))))
        apply retain (e.change i) (e.close i hi)
        exact (mul_le_mul_of_nonneg_right e.small (mass_nn u)).trans
          (by rw [one_div,inv_mul_eq_div]; exact heat_micro h (e.change i).pos u hq hu.le hσ)

theorem at_radius {k : ℕ} (hk : k ≤ last) (h₁ : t k ≤ s) (h₂ : s ≤ (1+δ/2)*t k) :
    Lower (matrixHeat M h) (B k) s δ := (e.post k hk).drift e.hd (e.ht k) h₁ h₂

end Evolution

#print axioms Evolution.post
end Critical.Shield.Prescribed.Phi
