import Critical.CollarRanges
import Critical.CollarFloor
import Critical.LocalMaskScale

/-! A single choice of radius for the Gaussian coordinate works
simultaneously for all layers and all mask sites. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed

def enlarge (ρ : ℝ) := 1+(2*Real.pi+1)*ρ

theorem enlarge_ge {ρ : ℝ} (h : 0 < ρ) : 1 ≤ enlarge ρ := by
  unfold enlarge
  exact le_add_of_nonneg_right (by positivity)

theorem sizes {ρ Q n N w W : ℝ} (hρ : 0 < ρ) (hQ : 32*enlarge ρ < Q)
    (hn : 2*Real.pi ≤ n) (hl : N ≤ 2*n) (hu : n ≤ 2*N)
    (hw : 0 < w) (hb : Real.exp (-5*n) ≤ w^2) (hs : w ≤ W) (hm : W ≤ 2*w)
    (ht : enlarge ρ*n*W ≤ 1) (z : UnitTorus) :
    Ranges (4*Q) n w (enlarge ρ*n*W) (ρ*n*W) z (Metric.ball z (Q*N*W)) := by
  have hn' := (show 0 < 2*Real.pi by positivity).trans_le hn
  have hN : 0 < N := by linarith only [hn',hu]
  have hW := hw.trans_le hs
  have he := enlarge_ge hρ
  have he' := zero_lt_one.trans_le he
  have hq : 0 < Q := (by positivity : 0 < 32*enlarge ρ).trans hQ
  have h₀ : n*w ≤ enlarge ρ*n*W :=
    mul_le_mul (le_mul_of_one_le_left hn'.le he) hs hw.le (by positivity)
  have hp := (mul_le_mul_of_nonneg_right hn hw.le).trans (h₀.trans ht)
  obtain ⟨hb₁,hb₂⟩ := floor_bounds n w hn'.le hw.le hb
  refine ⟨hb₁,?_,hp,hb₂,h₀,ht,?_,?_,?_,measurableSet_ball⟩
  · exact (le_mul_of_one_le_left hw.le (by linarith only [Real.one_le_pi_div_two])).trans hp
  · rw [← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (by unfold enlarge; linarith only [hρ]) hn') hW
  · apply Metric.closedBall_subset_ball
    rw [← mul_assoc,← mul_assoc]
    apply mul_lt_mul_of_pos_right _ hW
    linarith only [mul_le_mul_of_nonneg_left hu he'.le,mul_lt_mul_of_pos_right hQ hN]
  · apply Metric.ball_subset_closedBall.trans
    apply Metric.closedBall_subset_closedBall
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hl hq.le) hm hW.le (by positivity)).trans_eq ?_
    ring

variable {β N n L B : ℝ} {s : Setup β}
open Shield

theorem domain (m : Method s) (φ : UnitTorusMollifier) (i : Cutoff)
    (r : Mesh s N (micro L B i)) (hl : 0 ≤ L) (hb : 0 < B) (hn : 1 ≤ n)
    (j : ℕ) (hj : j < r.k) :
    let ρ := m.separation φ L B
    i.ε*φ.radius ≤ enlarge ρ*n*Real.sqrt (r.t (j+1)) := by
  intro ρ
  have hρ : 0 < ρ := m.separation_pos φ L B
  have hr : ρ ≤ enlarge ρ := by
    unfold enlarge
    linarith only [mul_pos Real.pi_pos hρ]
  have hh : i.ε*φ.radius ≤ m.padding φ i r j := le_max_left _ _
  have hx := m.separation_bound φ i r hl hb hn j hj
  have hy : 0 ≤ i.ε*φ.radius := mul_nonneg i.positive.le φ.radius_nonneg
  have ht := m.cellRadius_pos r (zero_lt_one.trans_le hn) j
  refine le_trans (b := ρ*n*Real.sqrt (r.t (j+1))) ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (zero_le_one.trans hn))
      (Real.sqrt_nonneg _))
  exact le_trans (by linarith only [ht,hh,hy]) hx

end Critical.Collar
