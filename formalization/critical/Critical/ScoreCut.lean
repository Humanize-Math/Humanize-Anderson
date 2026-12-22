import Critical.ScoreSmooth

/-! The sources can all be taken in one fixed cube, independently
of the number of probes in the bank. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

open scoped ContDiff

def box (B : ℝ) (x : Coordinates 4) :=
  ∏ i : Fin 4, Real.smoothTransition ((B+3)^2 - (x i)^2)

variable {B : ℝ}

theorem box_smooth (B : ℝ) : ContDiff ℝ ∞ (box B) := by
  apply contDiff_prod
  intro i _
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_apply ℝ ℝ i).pow 2))

theorem box_range (B : ℝ) (x : Coordinates 4) : box B x ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
    Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _)
      (fun _ _ => Real.smoothTransition.le_one _)⟩

theorem box_one (hb : 0 ≤ B) {x : Coordinates 4} (hx : ‖x‖ ≤ B+2) :
    box B x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply Real.smoothTransition.one_of_one_le
  have hh := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ B+2)).mp hx i
  rw [Real.norm_eq_abs] at hh
  nlinarith only [hb,sq_le_sq.mpr (hh.trans (le_abs_self _))]

theorem box_zero (hb : 0 ≤ B) {x : Coordinates 4} (hx : B+3 < ‖x‖) :
    box B x = 0 := by
  have hi := not_le.mpr hx
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hi
  push_neg at hi
  obtain ⟨i,hi⟩ := hi
  rw [Real.norm_eq_abs] at hi
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      (sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ B+3)]; exact hi.le))))

def cut (B : ℝ) (k : RareWeakPDETest) : RareWeakPDETest where
  value x := k.value x * box B x
  smooth := k.smooth.mul (box_smooth B)
  compact := k.compact.mul_right

theorem asLp_coe (k : RareWeakPDETest) :
    ⇑k.asLp =ᵐ[(volume : Measure (Coordinates 4))] k.value :=
  (k.smooth.continuous.memLp_of_hasCompactSupport k.compact).coeFn_toLp

theorem cut_norm (B : ℝ) (k : RareWeakPDETest) : ‖(cut B k).asLp‖ ≤ ‖k.asLp‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [asLp_coe k,asLp_coe (cut B k)] with x he hh
  rw [he,hh]
  change ‖k.value x * box B x‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (box_range _ _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (box_range _ _).2

theorem cut_pair (hb : 0 ≤ B) {δ : ℝ} {a : Window} (p : Ray a δ)
    (hw : a.width ≤ B*Real.sqrt a.t) (k : RareWeakPDETest) :
    ⟪(cut B k).asLp,p.image⟫_ℝ = ⟪k.asLp,p.image⟫_ℝ := by
  have hh := p.small hw
  have hs := (setIntegral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards with x; exact sq_nonneg _) (Lp.memLp p.image).integrable_sq.integrableOn).mp
    (le_antisymm hh (integral_nonneg fun x => sq_nonneg _))
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [asLp_coe k,asLp_coe (cut B k),
    (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).mp hs] with x he hh' hc
  by_cases hx : x ∈ Metric.closedBall (0:Coordinates 4) (B+2)
  · rw [hh',he,show (cut B k).value x = k.value x * box B x from rfl,
      box_one hb (by simpa using hx),mul_one]
  · have hz : (p.image x)^2 = 0 := hc hx
    rw [sq_eq_zero_iff.mp hz,inner_zero_right,inner_zero_right]

end Critical.Shield.Alarm.Selection

