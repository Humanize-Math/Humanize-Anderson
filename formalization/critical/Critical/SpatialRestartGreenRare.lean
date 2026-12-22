import Critical.SpatialRestartGreenCalm

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenRareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Tangent.Even
variable {μ : Measure Y} [IsFiniteMeasure μ] {V : Y → Op}
variable {B : ℝ} (q : Scheme β B)

private theorem free_scale {u v s t : ℝ} (hu : 0 < u) (hs : 0 < s) (ht : 0 < t)
    (hv : v^2 ≤ t^2) :
    s^3 * ((v/u)^2 * (L*u/t^2)^2) ≤ (s/t)^3 * L^2 * t := by
  calc
    _ = s^3 * (L^2 * v^2 / (t^2)^2) := by field_simp; ring
    _ ≤ s^3 * (L^2 * t^2 / (t^2)^2) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp; ring


def image (a b : Contact Y β) (z : Y) (T : Op) (p : PT) :=
  ((a.S^3:ℝ):ℂ) * ((((b.base/a.base)^2:ℝ):ℂ) *
    ⟪Shot.returned a b z (Reading.pulse a p.1),T (Shot.returned a b z (Reading.pulse a p.2))⟫_ℂ)

theorem affected {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : a.a = matrixHeat G hG)
    (h : a.a = b.a) (hs : Alarm.Thermal.Slender (-a.s)) (hl : 4*b.S ≤ a.S)
    (z : Y) (hz : Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B)
    (T : Op) (p : PT) :
    ‖Reading.drift a b z T p‖ ≤ ‖image a b z T p‖ +
      ((a.S/b.S)^3*q.L^2) * heated b T p (Real.exp (-a.s)) q.κ := by
  let r := Real.exp (-a.s)
  have he := (q.profile a b hG ha h.symm hs hl).2 z hz
  have hw (x : UnitTorus) := weaker (Real.exp_pos _) hs.1 (he x).free (half_lt_self q.positive).le
  have hp := pair T p (hw p.1) (hw p.2)
  rw [← sq] at hp
  have ha' := a.positive
  have hb' := b.positive
  rw [Reading.slip_entry,mul_sub,mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg ha'.le _),Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
    (pow_nonneg ha'.le _)).trans ?_
  rw [← mul_assoc ((b.base/a.base)^2), ←mul_assoc (a.S^3)]
  have he' : 0 ≤ amplitude (Shot.warm_pos b.positive) T p r (q.κ/2) := Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right
    (free_scale (L:=q.L) a.base_pos ha' hb' (Shot.Tariff.right b)) he').trans_eq ?_
  exact mul_assoc _ _ _

def rareBill (R H : ℝ) :=
  H + (R^3*q.L^2) * (radialCost (half_pos q.positive) * R^2*H)

theorem drift_rare {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : a.a = matrixHeat G hG)
    (h : a.a = b.a) (hs : Alarm.Thermal.Slender (-a.s)) (hl : 4*b.S ≤ a.S)
    (hz : ∀ z, Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B)
    (p : PT) {F : ℝ}
    (hm : AEStronglyMeasurable V μ)
    (hme : AEStronglyMeasurable (fun z => Reading.drift a b z (V z) p) μ)
    (hf : ∀ u : PT, Bound μ 128 (fun z => Reading.report b.positive (V z) u) F)
    (hi : Bound μ 128 (fun z => image a b z (V z) p) F) :
    Bound μ 128 (fun z => Reading.drift a b z (V z) p) (rareBill q (a.S/b.S) F) := by
  let R := a.S/b.S
  have ht := heated_bound b p (Real.exp_pos _) hs.1 q.positive hm (hf p).pos hf
  have hr : 0 < R := div_pos a.positive b.positive
  have hc := hi.norm.add (ht.scale (R^3*q.L^2)) (by decide)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R^3*q.L^2)] at hc
  refine hc.major hme ?_
  filter_upwards with z
  exact (affected q hG ha h hs hl z (hz z) (V z) p).trans (Real.le_norm_self _)

end Critical.Shield.Method.Vary.Gauge.Board.Green
