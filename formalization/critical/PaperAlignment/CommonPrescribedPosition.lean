import PaperAlignment.CommonPrescribedHistory
import Critical.MeterAccount

/-! Scale and coefficient estimates without the old smallness
constraint on the kinetic matrix. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedPositionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Input" => ℝ × State × State
open Method

structure Position (a : Gauge W φ m B n) (w : Input) : Prop where
  lo : 1 ≤ -w.1
  hi : -w.1 ≤ n+2
  allowed : Allowed a (-w.1) w.2.1

namespace Position
variable {w u : Input} (h : Position a w) (g : Position a u)

include h in
theorem pos : 0 < -w.1 := h.allowed.pos
include h in
theorem inside : Inside (-w.1) w.2.1 := h.allowed.inside

def data := record h.pos w.2.1

private theorem exp_move {x y T : ℝ} (hx : x ≤ T) (hy : y ≤ T) :
    |Real.exp x - Real.exp y| ≤ Real.exp T * |x-y| := by
  have hc {v z : ℝ} (hv : v ≤ T) :
      Real.exp v - Real.exp z ≤ Real.exp T * |v-z| := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z-v)) (Real.exp_pos v).le
    rw [← Real.exp_add,show v+(z-v)=z by ring] at hh
    exact (show Real.exp v - Real.exp z ≤ Real.exp v * |v-z| by
      linarith only [hh,mul_le_mul_of_nonneg_left (le_abs_self (v-z)) (Real.exp_pos v).le]).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (abs_nonneg _))
  exact abs_sub_le_iff.mpr ⟨hc hx,(hc hy).trans_eq (by rw [abs_sub_comm])⟩

private theorem start_dist (w u : Input) : |w.1-u.1| ≤ dist w u := by
  rw [← Real.dist_eq,Prod.dist_eq]
  exact le_max_left _ _

private theorem body_dist (w u : Input) : dist w.2.1 u.2.1 ≤ dist w u := by
  conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem mass_dist : |h.data.c-g.data.c| ≤ dist w u := by
  rw [data,data,(values _ _ h.inside).1,(values _ _ g.inside).1,← Real.dist_eq]
  refine le_trans ?_ (body_dist w u)
  rw [Prod.dist_eq]
  exact le_max_left _ _

theorem coupling_dist : |h.data.g-g.data.g| ≤ dist w u := by
  rw [data,data,(values _ _ h.inside).2.1,(values _ _ g.inside).2.1,← Real.dist_eq]
  refine le_trans ?_ (body_dist w u)
  conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem coupling_min : Real.pi / Real.sqrt (n+2) ≤ h.data.g := by
  rw [data,(values _ _ h.inside).2.1]
  refine (div_le_div_of_nonneg_left Real.pi_pos.le
    (Real.sqrt_pos.mpr h.pos) (Real.sqrt_le_sqrt h.hi)).trans ?_
  exact (div_le_iff₀ (Real.sqrt_pos.mpr h.pos)).mpr h.inside.strength.1

theorem coupling_max : h.data.g ≤ 8 := by
  rw [data,(values _ _ h.inside).2.1]
  have hs : 1 ≤ Real.sqrt (-w.1) := Real.le_sqrt_of_sq_le (by simpa using h.lo)
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h.pos)
  linarith only [hs,h.inside.strength.2,Real.pi_le_four]

def indexScale : RollingNoise.Range (Real.exp (-(n+2))) :=
  ⟨h.data.i.ε,by
    rw [data,record_scale]
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg h.hi),Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.pos.le)⟩⟩

theorem scale_dist : dist h.indexScale g.indexScale ≤ dist w u := by
  change dist h.data.i.ε g.data.i.ε ≤ _
  rw [data,data,record_scale,record_scale,neg_neg,neg_neg,Real.dist_eq]
  have hh := exp_move (show w.1 ≤ 0 by linarith only [h.lo])
    (show u.1 ≤ 0 by linarith only [g.lo])
  rw [Real.exp_zero,one_mul] at hh
  exact hh.trans (start_dist w u)

theorem threshold : B/h.data.i.ε^2 = B*Real.exp (2*(-w.1)) := by
  rw [div_eq_mul_inv,← one_div,Seed.inv_sq,data,record_length]

theorem maximum : B/h.data.i.ε^2 ≤ B*Real.exp (2*(n+2)) := by
  rw [h.threshold]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h.hi])) (a.start 0).hb.le

theorem threshold_dist : |B/h.data.i.ε^2-B/g.data.i.ε^2| ≤
    2*(B*Real.exp (2*(n+2)))*dist w u := by
  have hb := (a.start 0).hb
  have hh := exp_move (show 2*(-w.1) ≤ 2*(n+2) by linarith only [h.hi])
    (show 2*(-u.1) ≤ 2*(n+2) by linarith only [g.hi])
  rw [← mul_sub,neg_sub_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sub_comm u.1] at hh
  rw [h.threshold,g.threshold,← mul_sub,abs_mul,abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left hh hb.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (start_dist w u)
    (by positivity : 0 ≤ 2*(B*Real.exp (2*(n+2)))))
  ring

def noise (z : ℕ → Ω) := φ.sample (Seed.copy W 0) h.data.i.ε z

theorem kinetic_dist : ‖w.2.1.2.2-u.2.1.2.2‖ ≤ dist w u := by
  rw [← dist_eq_norm]
  refine le_trans ?_ (body_dist w u)
  conv_rhs => rw [Prod.dist_eq,Prod.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

#print axioms scale_dist
end Position
end Critical.Shield.Prescribed
