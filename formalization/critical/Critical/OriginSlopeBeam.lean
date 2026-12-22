import Critical.OriginSlopeOperator

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamSlopeBeamFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamSlopeBeamTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Slope
open TwoLoop.Return.Difference
variable {Q : KineticMatrix} {h : ℝ} (l : Fin 4)

variable {a₀ : Contact (Tape j) δ} {σ : ℝ}

def budget (B δ A : ℝ) := 240*price B δ+2*A

private theorem scale_sub (hw : 0 < w) (hh : 0 < h) (f g : H) :
    ‖(w:ℂ) • change l h f - (w:ℂ) • change l h g‖ ≤ w*(2/h)*‖f-g‖ := by
  rw [← smul_sub,sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hw.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound _ hh _) hw.le

private theorem scaled_cost (hw : 0 < w) (σ R A : ℝ) :
    w*(2/(w*Real.exp (-(σ/4*(R/w)))))*toll w A σ (R/2) = toll w (2*A) (σ/4) R := by
  let e := Real.exp (-(σ/4*(R/w)))
  have he : 0 < e := Real.exp_pos _
  have hx : Real.exp (-(σ*(R/2/w))) = e*e := by
    unfold e
    rw [← Real.exp_add]
    congr 1;ring
  unfold toll
  rw [hx]
  change w*(2/(w*e))*(w^2*A*(e*e)) = w^2*(2*A)*e
  field_simp;ring

theorem beam (hq : matrixCube Q (1/8)) (hy : a₀.a = matrixHeat Q hq)
    (hf : Frame a₀ w B C κ) (hx : Beam (liftOp a₀) w A D σ) (hs : 0 < σ) :
    Beam (vector a₀ l Q hq) w (budget B δ A) (2*D) (σ/4) := by
  have hw := hf.lower
  have hb := hf.cost
  have hd := hx.radius
  have hp := a₀.pos
  have ha := hx.cost
  have he : 0 ≤ price B δ := by unfold price;positivity
  have hi {x : UnitTorus} {f : H} (h : Probe w x f) (z : Tape j) :
      ‖vector a₀ l Q hq z f‖ ≤ w^2*(32*price B δ) := by
    exact (vector_size l hq hf z f).trans ((mul_le_mul_of_nonneg_left h.size
      (by positivity : 0 ≤ 2*price B δ)).trans_eq (by ring))
  have hj {x : UnitTorus} {f : H} (h : Probe w x f) (z : Tape j) (R : ℝ) :
      ‖vector a₀ l Q hq z f -
        (w:ℂ) • change l (w*Real.exp (-(σ/4*(R/w)))) (liftOp a₀ z f)‖ ≤
      toll w (96*price B δ) (σ/4) R := by
    have hh := approx l hq hy hf (h:=w*Real.exp (-(σ/4*(R/w)))) (by positivity) z f
    rw [mul_div_cancel_left₀ _ hw.ne'] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left h.size
      (by positivity : 0 ≤ 6*Real.exp (-(σ/4*(R/w)))*price B δ)).trans_eq
      (by unfold toll;ring))
  have hen : 0 ≤ budget B δ A := by unfold budget;positivity
  have hD (R : ℝ) (hr : 2*D*w ≤ R) : 16*w ≤ R := by
    nlinarith only [hr,mul_le_mul_of_nonneg_right hd hw.le]
  refine ⟨hw,by linarith only [hd],hen,measured a₀ l hq,?_,?_,?_⟩
  · intro x f h z
    exact (hi h z).trans (mul_le_mul_of_nonneg_left
      (by unfold budget; linarith only [ha,he]) (sq_nonneg _))
  · intro x f h z R hr
    let d := w*Real.exp (-(σ/4*(R/w)))
    have hh : 0 < d := by unfold d;positivity
    have hw' := hD R hr
    have ht : 0 < R := by linarith only [hw,hw']
    have hv : Real.exp (-(σ/4*(R/w))) ≤ 1 := Real.exp_le_one_iff.mpr (by simp;positivity)
    have hu : d ≤ w := mul_le_of_le_one_right hw.le hv
    obtain ⟨c,hc,-,hc'⟩ := hx.cut h z (R:=R/2) (by linarith only [hr])
    have he' : ‖vector a₀ l Q hq z f-(w:ℂ) • change l d c‖ ≤
        toll w (96*price B δ+2*A) (σ/4) R := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((w:ℂ) • change l d (liftOp a₀ z f)) _).trans
        ((add_le_add (hj h z R) ((scale_sub l hw hh _ _).trans
          (mul_le_mul_of_nonneg_left hc' (by positivity)))).trans_eq ?_)
      unfold d
      rw [scaled_cost hw]
      unfold toll;ring
    refine ⟨(w:ℂ) • change l d c,((inside l hh hc).mono (by linarith only [hw',hu,hw])).smul _,?_,?_⟩
    · have h₀ := norm_sub_norm_le ((w:ℂ) • change l d c) (vector a₀ l Q hq z f)
      rw [norm_sub_rev] at h₀
      unfold toll at he'
      have h₁ := he'.trans (mul_le_of_le_one_right (by positivity) hv)
      unfold budget
      linarith only [h₀,h₁,hi h z,mul_nonneg (sq_nonneg w) he]
    exact he'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by unfold budget;linarith only [he]) (sq_nonneg w)) (Real.exp_pos _).le)
  intro x f h R hr u v hm
  let d := w*Real.exp (-(σ/4*(R/w)))
  have hh : 0 < d := by unfold d;positivity
  have ht : 0 < R := by linarith only [hD R hr,hw]
  have hl := hx.change h (R:=R/2) (by linarith only [hr]) (hm.shrink (y:=x)
    (by rw [dist_self];linarith only [ht]))
  let F (z : Tape j) := (w:ℂ) • change l d (liftOp a₀ z f)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F u) _).trans ?_
  refine (add_le_add (hj h u R) ((norm_sub_le_norm_sub_add_norm_sub _ (F v) _).trans
    (add_le_add ((scale_sub l hw hh _ _).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))) ((norm_sub_rev _ _).le.trans (hj h v R))))).trans ?_
  unfold d
  rw [scaled_cost hw]
  unfold toll budget
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg w) he)
    (Real.exp_pos (-(σ/4*(R/w)))).le]

end Slope

end Residual
end Critical.Trajectory.FirstContact.Outer

