import Critical.AnnulusFreeTwinMask
import Critical.AnnulusFreeApertureRaw
import Critical.AnnulusPointPrice

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace
open Cylindrical.Channel Cylindrical.Local
local instance arcGreenKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 100000

variable {n l : ℕ} [NeZero n] {N θ M g κ B : ℝ} {x : UnitTorus}
    {v : View n N θ} {F : Directions l →L[ℝ] UnitTorusOperator}
    {i j : Cell n} {u : Directions l}
local notation "R₁" => 256*(1+|M|)*Real.log N/(n:ℝ)
local notation "t₀" => 1/(n:ℝ)
local notation "D₁" => Directions l



local notation "PT" => UnitTorus × UnitTorus
open Critical.Shield.Method.Vary.Gauge.Board

def greenForm (v : View n N θ) (p : PT) : UnitTorusOperator →L[ℝ] ℝ :=
  (t₀)^6 • Complex.reCLM.comp ((v.globalEntry p).restrictScalars ℝ)

omit [NeZero n] in
theorem greenForm_apply (p : PT) (T : UnitTorusOperator) :
    v.greenForm p T = (t₀)^6 * (v.kernel T p).re := rfl

omit [NeZero n] in
theorem greenForm_report (hv : v.old = (t₀)^2) (p : PT) (T : UnitTorusOperator) :
    v.greenForm p T = (Reading.report v.active T p).re := by
  rw [greenForm_apply,Reading.report,Complex.re_ofReal_mul]
  rw [show v.old^3 = (t₀)^6 by rw [hv];ring]
  rfl

omit [NeZero n] in
theorem greenForm_max (hv : v.old = (t₀)^2) (p : PT) (T : UnitTorusOperator) :
    ‖v.greenForm p T‖ ≤ Reading.report_bound.choose * v.old * ‖T‖ := by
  rw [greenForm_report hv,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    (Reading.report_bound.choose_spec.2 v.active (by linarith only [v.spans,v.small]) T p)

theorem greenForm_bound (p : PT) (T : UnitTorusOperator) {a : ℝ}
    (ht : |(v.kernel T p).re| ≤ a/(t₀)^6) : |v.greenForm p T| ≤ a := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [greenForm_apply,abs_mul,abs_of_nonneg (by positivity),mul_comm]
  exact (le_div_iff₀ (by positivity)).mp ht

theorem Pattern.green (h : Pattern v x M g κ B F) (hκ : 0 < κ)
    (hB : 0 ≤ B) (hg : 0 < g) (p : PT) (u : Directions l) :
    |v.greenForm p (F u)| ≤ g*B*‖u‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  refine greenForm_bound p _ ?_
  exact (h.spatial u p).trans <| mul_le_of_le_one_right (by positivity) <|
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))

end Critical.Tangent.FreeSum.View
