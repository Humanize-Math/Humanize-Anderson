import PaperAlignment.EarlierFocusedRatio
import PaperAlignment.EarlierFocusedIdentity
import PaperAlignment.EarlierDriftCut
import PaperAlignment.EarlierDriftChoice

/-! A common polynomial and one localization exponent for the two returned probe columns. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
open Board Shot.Backheat
local notation "H" => UnitTorusL2

theorem earlier_focused_bill (q : Plan β) {C D η δ J₀ M₀ θ : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hη : 0 < η) (hδ : 0 < δ) (hJ : 0 < J₀) (hM₀ : 0 < M₀) (hθ : 0 < θ) :
    ∃ B₀ κ γ α : ℝ, 0 < B₀ ∧ 0 < κ ∧ 0 < γ ∧ 0 < α ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i j : ℕ} (hi : i ≤ j) (hj : j < s.grid.k)
      {u : ℝ} (hu : u ∈ s.grid.arc i), 2 ≤ A →
      let b := h.contact (hi.trans hj.le) hu
      let t := s.grid.t (j+1)
      let r := Real.sqrt t
      b.S ≤ t → t ≤ 1 → 2*Real.pi*r ≤ 1 →
      let cost := B₀*A^3/(b.S/t)^2
      ∀ (x : UnitTorus) (f : H) (z : ℕ → Ω) {R : ℝ}, 0 ≤ R →
      LocalLeg (warm_pos b.positive) f x r 1 J₀ →
      h.Vacant z x (A^2*r) (2*(b.S/16)) i j →
      CompactInput (h.selected hj z f) x r (t*C) δ →
      let free := fun z => h.earlierFocusedReturn hj (hi.trans hj.le) hu z f
      ShellBill (warm_pos b.positive) x r κ cost
        (cost*Real.exp (-(γ*A^2))) (free z) ∧
      ∀ z' : ℕ → Ω, h.Vacant z' x (A^2*r) (2*(b.S/16)) i j →
      CompactInput (h.selected hj z' f) x r (t*C) δ →
      ‖h.selected hj z f - h.selected hj z' f‖ ≤ t*(D*Real.exp (-(η*R))) →
      (∀ l ∈ Finset.Ico i j, ∀ y, dist y x ≤ R/10*r+Real.sqrt (s.grid.t (l+1)) →
        |h.mask l z y-h.mask l z' y| ≤ M₀*Real.exp (-(θ*R))) →
      ShellBill (warm_pos b.positive) x r κ (cost*Real.exp (-(α*R)))
        (cost*Real.exp (-(γ*A^2))) (free z - free z') := by
  obtain ⟨F,ε,hF,hε,hw⟩ := earlier_focused_free hδ hC hD hJ
  let L := |q.setup.loss.K*q.setup.M|
  let κ := min ε (δ/68)
  let γ := min (δ/4) (1/12800)
  let α := min θ (min (η/2) (δ/20))
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : 34*κ ≤ δ/2 := by linarith only [show κ ≤ δ/68 from min_le_right _ _]
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ ≤ δ/4 := min_le_left _ _
  have hγ₀ : γ ≤ 1/12800 := min_le_right _ _
  have hα : 0 < α := by unfold α; positivity
  have hl : 0 ≤ L := abs_nonneg _
  let M := 1+F+9*(ShellPrice δ L C + DriftPrice δ L C D M₀)
  have hc : 0 ≤ ShellPrice δ L C := by unfold ShellPrice; positivity
  have hd : 0 ≤ DriftPrice δ L C D M₀ := by unfold DriftPrice TwinPrice ShellPrice; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,κ,γ,α,hM,hk,hγ,hα,?_⟩
  intro Ω _ P W φ B A m s w h i j hi hj u hu ha b t r hb ht hπ cost x f z R hR hf hv hcol free
  have hp := b.positive
  have ht' : 0 < t := s.grid.pos (j+1)
  have hr : 0 < r := Real.sqrt_pos.mpr ht'
  have hu' : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht⟩
  have hR₀ : Real.sqrt (s.grid.t j) ≤ r := Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ j) hj)
  have hp₀ : Shot.price s i j ≤ L*A/b.S := patch_price h (hi.trans hj.le) hu hj.le
  have leg (z : ℕ → Ω) (hV : h.Vacant z x (A^2*r) (2*(b.S/16)) i j) :=
    h.exact_patch (warm_pos b.positive) hi hj.le hR₀ hV hp₀
  let E := Real.exp (-(η/2*R))
  have he : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hw' := hw (E:=E) (warm_pos hp) hp hb ht hπ le_rfl
    (Frozen.cube (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos) q.setup.small) h.cube hf hcol
  have ha₀ : 0 ≤ A := by linarith only [ha]
  have hb₀ : 0 < b.S/t := by positivity
  have hb₁ : b.S/t ≤ 1 := (div_le_one ht').mpr hb
  constructor
  · have hh := (leg z hv).total hr hu' hk.le (by linarith only [hk',hδ] : 34*κ ≤ δ)
      hcol ha (by linarith only [hγ',hδ] : γ ≤ δ/2) hγ₀
      (h:=0) (fun hh => (lt_irrefl _ hh).elim)
    rw [show ShellGain δ 0 = 1 by simp [ShellGain],mul_one,mul_assoc 9 (A^2),earlier_sprice_ratio] at hh
    unfold free
    rw [h.earlier_focused_identity]
    exact ShellBill.merge_base ha hF hc (show F+9*ShellPrice δ L C ≤ M by unfold M; linarith only [hd])
      (Real.exp_pos _).le (trim_leg hr hu' (show κ ≤ ε from min_le_left _ _) le_rfl hw'.1)
      (earlier_sprice_base hb₀ hb₁ hc ha₀ (Real.exp_pos _).le hh)
  intro z' hv' hcol' hinput hmarks
  have h₃ : α ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : α ≤ δ/20 := (min_le_right _ _).trans (min_le_right _ _)
  let Z := M₀*Real.exp (-(α*R))
  have hz : 0 ≤ Z := by unfold Z; positivity
  have h₅ : M₀*Real.exp (-(θ*R)) ≤ Z := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hR))) hM₀.le
  obtain ⟨U,hU,hU'⟩ := h.earlier_patch_clip (R:=R/10*r) (warm_pos b.positive) hz hi hj.le hR₀ hv hv'
    (fun l hl v hv => (hmarks l hl v hv).trans h₅)
  rw [←mul_assoc] at hinput
  have hh := (leg z hv).drift (leg z' hv') (hU.raise (mul_le_mul_of_nonneg_right hp₀ hz))
    hr hu' hk.le hk' hcol hcol' ha hγ' hγ₀ (mul_nonneg ht'.le hD.le) hR hη.le h₃ h₄ hM₀.le hα.le hinput hU'
  rw [mul_assoc 9 (A^2),earlier_dprice_ratio] at hh
  have he' : E ≤ Real.exp (-(α*R)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h₃ hR))
  have hg := hw'.2 hcol' (Real.exp_pos _).le he (by
    unfold E
    rw [sq,←Real.exp_add,show -(η/2*R) + -(η/2*R) = -(η*R) by ring]
    exact hinput)
  have hw₀ := trim_leg hr hu' (show κ ≤ ε from min_le_left _ _)
    (mul_le_mul_of_nonneg_left he' (div_nonneg hF (sq_nonneg _))) hg
  unfold free
  rw [h.earlier_focused_identity,h.earlier_focused_identity,sub_sub_sub_comm]
  exact ShellBill.merge ha hF hd (show F+9*DriftPrice δ L C D M₀ ≤ M by unfold M;linarith only [hc])
    (Real.exp_pos _).le (Real.exp_pos _).le hw₀
    (earlier_sprice_up hb₀ hb₁ hd ha₀ (Real.exp_pos _).le (Real.exp_pos _).le hh)

#print axioms earlier_focused_bill
end Room
end Gauge
end Critical.Shield.Method.Vary