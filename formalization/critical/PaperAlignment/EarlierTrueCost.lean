import PaperAlignment.EarlierTwin

/-! Polynomial normalization and recombination with the free term. -/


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
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


variable {A L C δ h γ η α b c B₀ Z : ℝ}

theorem ShellPrice.scale (A b δ L C : ℝ) :
    A^2*ShellPrice δ (L*A/b) (C/b) = ShellPrice δ L C * A^3/b^2 := by
  unfold ShellPrice
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem TwinPrice.scale (A b δ L C D : ℝ) :
    A^2*TwinPrice δ (L*A/b) (C/b) (D/b) = TwinPrice δ L C D * A^3/b^2 := by
  unfold TwinPrice ShellPrice
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem ShellBill.merge (hA : 2 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hL : C+9*D ≤ L) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (hf : LocalLeg ht f x r κ (C/b^2*E))
    (hg : ShellBill ht x r κ (D*A^3/b^2*E) (9*(D*A^3/b^2)*Z) g) :
    ShellBill ht x r κ (L*A^3/b^2*E) (L*A^3/b^2*Z) (f-g) := by
  have ha : 1 ≤ A^3 := one_le_pow₀ (by linarith only [hA])
  have ha' : 0 ≤ A^3 := zero_le_one.trans ha
  have hf' : ShellBill ht x r κ (C/b^2*E) 0 f := ⟨f,hf,by simp⟩
  have hb : C+D*A^3 ≤ L*A^3 := by
    have hh : C+D ≤ L := by linarith only [hD,hL]
    linarith only [mul_le_mul_of_nonneg_right hh ha',le_mul_of_one_le_right hC ha]
  have hc : 9*(D*A^3) ≤ L*A^3 := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC,hL]) ha'
  refine (hf'.sub hg).enlarge ?_ ?_
  · rw [←add_mul,←add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb (sq_nonneg _)) hE
  rw [zero_add,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg _)) hZ

theorem ShellBill.merge_base (hA : 2 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hL : C+9*D ≤ L) (hZ : 0 ≤ Z)
    (hf : LocalLeg ht f x r κ (C/b^2))
    (hg : ShellBill ht x r κ (D*A^3/b^2) (9*(D*A^3/b^2)*Z) g) :
    ShellBill ht x r κ (L*A^3/b^2) (L*A^3/b^2*Z) (f-g) := by
  have hh := ShellBill.merge (b:=b) (κ:=κ) (f:=f) (g:=g) (ht:=ht) (x:=x) (r:=r)
    hA hC hD hL zero_le_one hZ (by rwa [mul_one]) (by rwa [mul_one])
  simpa only [mul_one] using hh

#print axioms ShellBill.merge
end Gauge.Board
end Critical.Shield.Method.Vary