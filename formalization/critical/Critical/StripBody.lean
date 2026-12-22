import Critical.RecordChart

/-! Physical coordinates for backward integration. The second scalar is
the coupling g. The last ten coordinates are the centered upper triangle
of G, in the order used by Record.Box.coordinates. -/
noncomputable section
namespace Critical.Trajectory
open FixedMass Modes Lifts
open Set
set_option maxHeartbeats 370000

abbrev Body := ℝ × ℝ × MatrixData

namespace Body

def kinetic : Body →L[ℝ] MatrixData :=
  (ContinuousLinearMap.snd ℝ ℝ MatrixData).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × MatrixData))

def index (i j : Fin 4) : Fin 10 :=
  Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
    ⟨(min i j,max i j),min_le_max⟩

def G (x : Body) : KineticMatrix :=
  Matrix.of fun i j => (1:KineticMatrix) i j + x.2.2 (index i j)

theorem symm (x : Body) (i j : Fin 4) : G x i j = G x j i := by
  have he : index i j = index j i := by
    unfold index
    apply congrArg
    exact Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _))
  simp only [G,Matrix.of_apply,Matrix.one_apply,he,eq_comm (a := i) (b := j)]

theorem continuous_G (i j : Fin 4) : Continuous (fun x : Body => G x i j) := by
  simp only [G,Matrix.of_apply]
  fun_prop

theorem cube (x : Body) {r : ℝ} (h : ‖kinetic x‖ ≤ r) : matrixCube (G x) r := by
  intro i j
  rw [G,Matrix.of_apply,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (norm_le_pi_norm (kinetic x) (index i j)).trans h

def entry (i : Cutoff) (c : ℝ) : Body := (c,coupling i.strength i.ε,0)

theorem entry_cont (i : Cutoff) : Continuous (entry i) := by unfold entry; fun_prop

theorem initial (i : Cutoff) (c : ℝ) : G (entry i c) = 1 := by
  ext u v
  simp [G,entry]

variable {N : ℝ} (x : Body) (hN : 0 < N)

structure Inside (N : ℝ) (x : Body) : Prop where
  strength : x.2.1 * Real.sqrt N ∈ Icc Real.pi (2*Real.pi)
  mass : |x.1| ≤ 2*Real.exp (2*N)
  matrix : ‖kinetic x‖ ≤ 1/8

def cut (hN : 0 < N) (h : Inside N x) : Cutoff where
  ε := Real.exp (-N)
  strength := x.2.1 * Real.sqrt N
  positive := Real.exp_pos _
  small := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hN)
  coupling_pos := Real.pi_pos.trans_le h.strength.1

theorem length (h : Inside N x) : (cut x hN h).length = N := by
  change Real.log (1/Real.exp (-N)) = N
  rw [Real.exp_neg,one_div,inv_inv,Real.log_exp]

theorem corridor (h : Inside N x) : Record.Corridor N (cut x hN h) := by
  have hp := (cut x hN h).coupling_pos
  have hl : Real.pi ≤ (cut x hN h).strength := h.strength.1
  have hu : (cut x hN h).strength ≤ 2*Real.pi := h.strength.2
  refine ⟨length x hN h,?_,?_⟩
  · rw [Cutoff.y,length,le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) hN.le]
  · rw [Cutoff.y,length,div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le hl 2) hN.le]

def point (hN : 0 < N) (h : Inside N x) : Record.Point N 2 where
  i := cut x hN h
  c := x.1
  G := G x
  symm := symm x
  cube i j _ := cube x h.matrix i j
  size := corridor x hN h
  mass := h.mass

theorem g (h : Inside N x) : (point x hN h).g = x.2.1 := by
  change x.2.1 * Real.sqrt N / Real.sqrt (cut x hN h).length = x.2.1
  rw [length,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hN).ne']

end Body
end Critical.Trajectory
