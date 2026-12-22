import Critical.GapPartition
import Critical.GapSymbol

/-! Spectral gap for a sequence of positive masks with a fixed
anisotropic reference. Before each insertion, the heat test is detected
either by an earlier member of this very sequence or by the microscopic
kinetic estimate. Only the local mask leakage is used at low energy. -/
noncomputable section
namespace Critical.Screen
open FixedMass PAM4D MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def level (a : RealAxis.HeatSymbol) (F : Form) (t : ℝ) (u : UnitTorusDomain) :=
  F u + (⟪corr a t u,(u:UnitTorusL2)⟫_ℂ).re

def Lower (a : RealAxis.HeatSymbol) (F : Form) (t δ : ℝ) : Prop :=
  ∀ u, δ/t*mass u ≤ level a F t u

variable {a : RealAxis.HeatSymbol} {F G : Form} {s t δ : ℝ}

theorem Lower.drift (h : Lower a F s (3*δ)) (hd : 0 < δ) (hs : 0 < s)
    (hst : s ≤ t) (hstep : t ≤ (1+δ/2)*s) : Lower a F t δ := by
  intro u
  have hc : (4/s^2)*(t-s) ≤ 2*δ/s := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hs) hs]
    nlinarith only [mul_le_mul_of_nonneg_right hstep hs.le]
  have hb : δ/t ≤ 3*δ/s - (4/s^2)*(t-s) := by
    linear_combination div_le_div_of_nonneg_left hd.le hs hst + hc
  refine (mul_le_mul_of_nonneg_right hb (mass_nn u)).trans ?_
  rw [sub_mul]
  have hx := h u
  unfold level at hx ⊢
  unfold mass at hx ⊢
  linarith only [hx,corr_drop a hs hst (u:UnitTorusL2)]

structure Change (t : ℝ) where
  σ : ℝ
  pos : 0 < σ
  Φ : UnitTorusOperator
  K : UnitTorusOperator
  mask : Mask K
  M : ℝ
  large : 24 ≤ M

namespace Change
variable (b : Change t)
def close (δ : ℝ) : Prop := 16*‖massiveHeat 1 b.σ b.pos - b.Φ‖^2 ≤ δ

/-- Only the L² error of truncating the heat kernel enters here. -/
theorem retain (he : b.close δ) (u : UnitTorusL2)
    (h : δ*‖u‖^2 ≤ ‖massiveHeat 1 b.σ b.pos u‖^2) :
    δ/4*‖u‖^2 ≤ ‖b.Φ u‖^2 := by
  let P := massiveHeat 1 b.σ b.pos
  have hh : ‖P u‖ ≤ ‖P - b.Φ‖*‖u‖ + ‖b.Φ u‖ :=
    (show ‖P u‖ ≤ ‖(P-b.Φ) u‖ + ‖b.Φ u‖ by
      simpa only [ContinuousLinearMap.sub_apply,sub_add_cancel] using
        norm_add_le ((P-b.Φ) u) (b.Φ u)).trans (add_le_add ((P-b.Φ).le_opNorm u) le_rfl)
  have he' : 16*‖P - b.Φ‖^2 ≤ δ := he
  change δ*‖u‖^2 ≤ ‖P u‖^2 at h
  have hh' := h.trans (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  nlinarith only [hh',mul_le_mul_of_nonneg_right he' (sq_nonneg ‖u‖),
    sq_nonneg (‖P-b.Φ‖*‖u‖ - ‖b.Φ u‖),sq_nonneg ‖b.Φ u‖]

def U := correction b.M t b.Φ b.K
def add (F : Form) : Form := fun u => F u + (⟪(u:UnitTorusL2),b.U u⟫_ℂ).re

theorem increase (ht : 0 < t) (F : Form) (u : UnitTorusDomain) :
    F u ≤ b.add F u :=
  le_add_of_nonneg_right (b.mask.correction_nonneg (by linarith only [b.large]) ht _ _)

def Localized (a : RealAxis.HeatSymbol) (F : Form) (δ : ℝ) : Prop :=
  ∀ f, ∃ (n : ℕ) (u : Fin n → UnitTorusDomain),
    (∑ j, mass (u j)) = mass f ∧
    (∑ j, level a (b.add F) t (u j)) - δ/t*mass f ≤ level a (b.add F) t f ∧
    ∀ j, level a F t (u j) < 5*δ/t*mass (u j) →
      loss b.K (b.Φ (u j)) ≤ δ/8*mass (u j)

theorem restore (ht : 0 < t) (hd : 0 < δ) (h : Lower a F t δ) (hl : b.Localized a F δ)
    (hsee : ∀ u, level a F t u < 5*δ/t*mass u → δ/4*mass u ≤ ‖b.Φ u‖^2) :
    Lower a (b.add F) t (3*δ) := by
  intro f
  obtain ⟨n,u,hm,hi,hb⟩ := hl f
  refine gap_of_localized_forms Finset.univ (mass f) (level a (b.add F) t f) δ t
    (fun j => mass (u j)) (fun j => level a F t (u j)) (fun j => level a (b.add F) t (u j))
    hm hi (fun j _ => h (u j)) ?_
  intro j _
  by_cases hh : level a F t (u j) < 5*δ/t*mass (u j)
  · right
    have hu := b.mask.raise b.large ht hd (u j) (hsee _ hh) (hb _ hh)
    unfold level add U
    unfold mass
    linarith only [hu]
  · left
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith : 4*δ ≤ 5*δ) ht.le) (mass_nn _)).trans
        ((le_of_not_gt hh).trans (add_le_add (b.increase ht F _) le_rfl))

theorem detect (hs : 0 < s) (hsep : 20*s ≤ t) (hd : 0 < δ)
    (he : b.close δ) (hσ : 128*b.σ ≤ δ*s) (h : Lower a G s (3*δ)) (hm : ∀ u, G u ≤ F u)
    (u : UnitTorusDomain) (hu : level a F t u < 5*δ/t*mass u) :
    δ/4*mass u ≤ ‖b.Φ u‖^2 := by
  have ht : 0 < t := by linarith
  have hx := h u
  have hq : G u ≤ 5*δ/t*mass u :=
    (hm u).trans ((le_add_of_nonneg_right (corr_pos a ht (u:UnitTorusL2))).trans hu.le)
  have hc : s*(5*δ/t) ≤ δ/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ ht (by norm_num : (0:ℝ) < 4)]
    nlinarith only [mul_le_mul_of_nonneg_right hsep hd.le]
  have hg := mul_le_mul_of_nonneg_left hx hs.le
  rw [← mul_assoc, mul_div_cancel₀ _ hs.ne'] at hg
  have hq' := (mul_le_mul_of_nonneg_left hq hs.le).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hc (mass_nn _)))
  unfold level at hg
  unfold mass at hg hq' ⊢
  apply b.retain he
  linarith only [hg,hq',see_low a hs hd b.pos hσ (u:UnitTorusL2),
    mul_nonneg hd.le (sq_nonneg ‖(u:UnitTorusL2)‖)]

end Change

/-- The alternatives specify only radius inequalities. The earlier gap
is supplied by strong induction, including when k is the initial index. -/
structure Evolution (a : RealAxis.HeatSymbol) (B : ℕ → Form) (t : ℕ → ℝ)
    (δ : ℝ) (last : ℕ) where
  L : ℝ
  hd : 0 < δ
  small : δ ≤ 1/4
  ht : ∀ i, 0 < t i
  initial : Lower a (B 0) (t 0) (3*δ)
  kinetic : ∀ u : UnitTorusDomain,
    1/2*(⟪bareDomainOperator 1 u,(u:UnitTorusL2)⟫_ℂ).re - L*mass u ≤ B 0 u
  change : ∀ i, Change (t (i+1))
  close : ∀ i < last, (change i).close δ
  times : ∀ i < last, t i ≤ t (i+1) ∧ t (i+1) ≤ (1+δ/2)*t i
  update : ∀ i < last, B (i+1) = (change i).add (B i)
  split : ∀ i < last, Lower a (B i) (t (i+1)) δ → (change i).Localized a (B i) δ
  earlier : ∀ i < last,
    (∃ k ≤ i, 20*t k ≤ t (i+1) ∧ 128*(change i).σ ≤ δ*t k) ∨
    8*(change i).σ*(5*δ/t (i+1)+L) ≤ 1

namespace Evolution
variable {B : ℕ → Form} {t : ℕ → ℝ} {last : ℕ} (e : Evolution a B t δ last)
include e

theorem increase {k i : ℕ} (h : k ≤ i) (hi : i ≤ last) (u : UnitTorusDomain) : B k u ≤ B i u := by
  induction h with
  | refl => exact le_rfl
  | @step i hk ih =>
    rw [e.update i hi]
    exact (ih (Nat.le_of_succ_le hi)).trans ((e.change i).increase (e.ht _) _ _)

theorem post (i : ℕ) (hi : i ≤ last) : Lower a (B i) (t i) (3*δ) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact e.initial
    | succ i =>
      have h := (ih i (Nat.lt_succ_self _) (Nat.le_of_succ_le hi)).drift
        e.hd (e.ht i) (e.times i hi).1 (e.times i hi).2
      rw [e.update i hi]
      refine (e.change i).restore (e.ht _) e.hd h (e.split i hi h) ?_
      rcases e.earlier i hi with ⟨k,hk,hks,hσ⟩ | hσ
      · exact (e.change i).detect (e.ht k) hks e.hd (e.close i hi) hσ (ih k (Nat.lt_succ_of_le hk)
          (hk.trans (Nat.le_of_succ_le hi))) (e.increase hk (Nat.le_of_succ_le hi))
      · intro u hu
        have hq := (e.kinetic u).trans ((e.increase (Nat.zero_le i) (Nat.le_of_succ_le hi) u).trans
          (le_add_of_nonneg_right (corr_pos a (e.ht (i+1)) (u:UnitTorusL2))))
        apply (e.change i).retain (e.close i hi)
        exact (mul_le_mul_of_nonneg_right e.small (mass_nn u)).trans
          (by rw [one_div,inv_mul_eq_div]; exact heat_micro (e.change i).pos u hq hu.le hσ)

theorem at_radius {k : ℕ} (hk : k ≤ last) (h₁ : t k ≤ s) (h₂ : s ≤ (1+δ/2)*t k) :
    Lower a (B k) s δ := (e.post k hk).drift e.hd (e.ht k) h₁ h₂

end Evolution
end Critical.Screen
