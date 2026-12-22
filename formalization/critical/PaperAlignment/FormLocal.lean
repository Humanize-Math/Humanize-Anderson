import Critical.JointOffRough
import Critical.JointOffLocality

/-! Local comparison of the full two-end rough statistic, with
polynomial weight and continuous spatial windows. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {j : ℕ} {F : Tape j → Test} {w H b U z z' : ℝ} {a d : Tape j}
  {o x y : UnitTorus}

def weight (w : ℝ) (x y : UnitTorus) := w^6*(1+dist x y/w)^16
def Bound (f : Test) (w z : ℝ) (o : UnitTorus) :=
  ∀ x ∈ Metric.closedBall o (2*w), ∀ y, weight w x y * |f (x,y)| ≤ z

theorem measurable_event (hf : Measurable (joint F)) (hw : 0 < w) (o : UnitTorus) (z : ℝ) :
    MeasurableSet {a | Bound (F a) w z o} := by
  let D := ↥(Metric.closedBall o (2*w) ×ˢ (univ : Set UnitTorus))
  letI : Nonempty D := ⟨⟨(o,o),Metric.mem_closedBall_self (by positivity),mem_univ _⟩⟩
  let G (a : Tape j) (p : D) := weight w p.1.1 p.1.2 * |F a p.1|
  have hc (a) : Continuous (G a) := by
    exact (continuous_const.mul
      ((continuous_const.add ((continuous_subtype_val.fst.dist
        continuous_subtype_val.snd).div_const w)).pow 16)).mul
          (((F a).continuous.comp continuous_subtype_val).abs)
  have hm (p : D) : Measurable (fun a => G a p) :=
    measurable_const.mul (hf.comp (measurable_const (a := p.1) |>.prodMk measurable_id)).abs
  convert measurableSet_forall_continuous_le G hc hm z using 1
  ext a
  exact ⟨fun h p => h _ p.2.1 _,fun h x hx y => h ⟨(x,y),hx,mem_univ _⟩⟩

theorem compare_exponential (hf : Local F w H b) (hw : 0 < w) (hH : 0 ≤ H) (hb : 0 < b)
    (hu : 1024 ≤ U) (hx : x ∈ Metric.closedBall o (2*w))
    (he : ∀ i, ∀ t ∈ testing (U*w) o, (a i t).re = (d i t).re) :
    |F a (x,y) - F d (x,y)| ≤ 2*H*w⁻¹^6 * (edge (b/2) w x y * Real.exp (-(b/512*U))) := by
  have hp := Metric.mem_closedBall.mp hx
  have hu₀ : 0 ≤ U := by linarith
  have hc : 1024*w ≤ U*w := by gcongr
  have hR : U*w/128 ≤ U*w/(32*Real.pi) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [Real.pi_le_four])
  rw [edge,neg_mul,← Real.exp_add]
  by_cases h : dist x y ≤ U*w/256
  · have h₀ := hf.near (U*w) (le_trans (by linarith only [hc,hw]) hR) o a d he x y
      (le_trans (by linarith only [hc,hw,hp]) hR)
      (le_trans ((dist_triangle y x o).trans (by rw [dist_comm y x]; linarith only [hp,hc,h,hw])) hR)
    rw [mul_div_cancel_right₀ _ hw.ne'] at h₀
    refine h₀.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
    · gcongr; linarith
    have hu' : dist x y/w ≤ U/256 := (div_le_div_of_nonneg_right h hw.le).trans_eq
      (by field_simp; ring)
    linarith only [mul_le_mul_of_nonneg_left hu' hb.le,mul_nonneg hb.le hu₀]
  · have h₀ := (abs_sub _ _).trans (add_le_add (hf.decay a x y) (hf.decay d x y))
    rw [← two_mul,← mul_assoc,← mul_assoc] at h₀
    apply h₀.trans
    have hu' : U/256 ≤ dist x y/w :=
      (le_div_iff₀ hw).mpr (by linarith only [h])
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hu' hb.le])) (by positivity)

theorem weighted (hw : 0 < w) (hH : 0 ≤ H) (hb : 0 < b) :
    weight w x y * (H*w⁻¹^6*edge b w x y) ≤ H*loss b := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have hh := edge_polynomial hb hw x y
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ H*w⁻¹^6)) (by unfold weight; positivity : 0 ≤ weight w x y)).trans_eq ?_
  unfold weight physicalNonlinearWeight
  field_simp
  ring

theorem bounded (hf : Local F w H b) (hw : 0 < w) (hH : 0 ≤ H) (hb : 0 < b) (a : Tape j)
    (o : UnitTorus) : Bound (F a) w (H*loss b) o := by
  intro x _ y
  have hh := hf.decay a x y
  rw [← neg_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh
    (by unfold weight; positivity : 0 ≤ weight w x y)).trans (weighted hw hH hb)

theorem transfer (hf : Local F w H b) (hw : 0 < w) (hH : 0 ≤ H) (hb : 0 < b)
    (hu : 1024 ≤ U)
    (he : ∀ i, ∀ t ∈ testing (U*w) o, (a i t).re = (d i t).re)
    (hz : z + 2*H*loss (b/2)*Real.exp (-(b/512*U)) ≤ z') (h : Bound (F d) w z o) :
    Bound (F a) w z' o := by
  intro x hx y
  have h₀ := compare_exponential (y := y) hf hw hH hb hu hx he
  rw [← mul_assoc] at h₀
  have hd : 0 ≤ weight w x y := by unfold weight; positivity
  have he' := mul_le_mul_of_nonneg_left h₀ hd
  rw [← mul_assoc] at he'
  have hu' := he'.trans (mul_le_mul_of_nonneg_right (weighted hw (by positivity) (half_pos hb))
    (Real.exp_pos _).le)
  refine le_trans ?_ ((add_le_add (h x hx y) hu').trans hz)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hd
  have hw' := abs_add_le (F d (x,y)) (F a (x,y)-F d (x,y))
  rwa [show F d (x,y) + (F a (x,y)-F d (x,y)) = F a (x,y) by ring] at hw'

end Critical.Shield.Alarm.OffBall.Source.Rows