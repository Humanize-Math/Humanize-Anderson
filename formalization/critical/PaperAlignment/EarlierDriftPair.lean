import PaperAlignment.EarlierTrueCost

/-! Endpoint comparison when the two patches agree up to a globally small correction. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open Shot Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local notation "Op" => UnitTorusOperator
variable {A L C δ h γ η α : ℝ} {S T : Op}

theorem PatchLeg.raise (hp : PatchLeg ht x r A L T) (hL : L ≤ M) :
    PatchLeg ht x r A M T := by
  refine ⟨hp.bound.trans hL,?_⟩
  intro l hl hh u hu
  obtain ⟨v,hv,hv',hv''⟩ := hp.preimage l hl hh u hu
  have he : 0 ≤ leak ⌊A⌋₊ := by unfold leak; positivity
  exact ⟨v,hv,hv'.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)),
    hv''.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL
      (by positivity)) (norm_nonneg _))⟩

theorem PatchLeg.plus (hp : PatchLeg ht x r A L T) (hq : PatchLeg ht x r A M S) :
    PatchLeg ht x r A (L+M) (T+S) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hp.bound hq.bound),?_⟩
  intro l hl hh u hu
  rw [ContinuousLinearMap.add_apply,add_mul,mul_add,add_mul]
  exact (hp.preimage l hl hh u hu).join (hq.preimage l hl hh u hu)

def DriftPrice (δ L C D M : ℝ) :=
  TwinPrice δ (L+L*M) C D + ShellPrice δ (L*M) C

theorem DriftPrice.scale (A b δ L C D M : ℝ) :
    A^2*DriftPrice δ (L*A/b) (C/b) (D/b) M = DriftPrice δ L C D M * A^3/b^2 := by
  unfold DriftPrice TwinPrice ShellPrice
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem PatchLeg.drift {U : Op}
    (hp : PatchLeg ht x r A L T) (hq : PatchLeg ht x r A L S)
    (hu : PatchLeg ht x r A (L*(M*Real.exp (-(α*R)))) U)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ κ) (hk' : 34*κ ≤ δ/2)
    (hf : CompactInput f x r C δ) (hg : CompactInput g x r C δ) (hA : 2 ≤ A)
    (hγ : γ ≤ δ/4) (hγ' : γ ≤ 1/12800)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hη : 0 ≤ η) (hα : α ≤ η/2) (hα' : α ≤ δ/20)
    (hM : 0 ≤ M) (hα₀ : 0 ≤ α)
    (hfg : ‖f-g‖ ≤ D*Real.exp (-(η*R)))
    (hz : ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/10*r) x) →
      T (u:H)-S (u:H) = U (u:H)) :
    ShellBill ht x r κ (A^2*DriftPrice δ L C D M*Real.exp (-(α*R)))
      (9*A^2*DriftPrice δ L C D M*Real.exp (-(γ*A^2))) (T f - S g) := by
  have hd : 0 ≤ δ := by linarith only [hk,hk']
  have hc := (norm_nonneg _).trans hf.1
  have hl := (norm_nonneg _).trans hp.bound
  have he : Real.exp (-(α*R)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα₀ hR))
  have hs := hq.plus (hu.raise (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hM he) hl))
  have ht₀ := (hp.raise (le_add_of_nonneg_right (mul_nonneg hl hM))).pair hs hr hr' hk hk'
    hf hg hA hγ hγ' hD hR hη hα hα' hfg (by
      intro u hv
      rw [ContinuousLinearMap.add_apply,←hz u hv,add_sub_cancel])
  have ht₁ := hu.total hr hr' hk (by linarith only [hd,hk'] : 34*κ ≤ δ) hg hA
    (by linarith only [hγ,hd]) hγ' (h:=0) (fun hh => (lt_irrefl _ hh).elim)
  rw [show ShellGain δ 0 = 1 by simp [ShellGain],mul_one,
    show ShellPrice δ (L*(M*Real.exp (-(α*R)))) C =
      ShellPrice δ (L*M) C * Real.exp (-(α*R)) by unfold ShellPrice;ring] at ht₁
  have hh := ht₀.add ht₁
  rw [ContinuousLinearMap.add_apply,←sub_sub,sub_add_cancel] at hh
  refine hh.enlarge (le_of_eq (by unfold DriftPrice;ring)) ?_
  unfold DriftPrice
  rw [mul_add (9*A^2),add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by unfold ShellPrice; positivity) he) (by positivity)) (by positivity))

end Gauge.Board
end Critical.Shield.Method.Vary