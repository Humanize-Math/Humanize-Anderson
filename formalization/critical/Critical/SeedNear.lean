import Critical.ClockSingle

/-! Uniform approach of the kinetic tensors to the identity.
Each upper entry is followed up to the physical terminal scale, whose
matrix is exactly the identity even for a partial last interval. -/
noncomputable section
namespace Critical.Trajectory.Chart
open Modes Filter
set_option maxHeartbeats 320000

theorem MatrixStep.entry {G H : KineticMatrix} {B : ℝ} (h : MatrixStep G H B)
    {m n : Fin 4} (hmn : m ≤ n) : |G m n - H m n| ≤ B := by
  obtain ⟨U,V,hh⟩ := h
  obtain ⟨ha,hb,hc⟩ := hh m n hmn
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]

theorem Propagation.matrix_bound {q : Chart} {C δ x : ℝ} {i : Cutoff} {j k : ℕ}
    (h : q.Propagation C δ i x j) (hC : 0 < C) (hjk : j ≤ k) (hk : k < i.last) :
    matrixCube (q.record i x k).matrix (C / scale k) := by
  refine matrixCube_of_upper (q.record i x k).symm ?_
  intro m n hmn
  let z (l : ℕ) := q.matrixAt i x l m n - (1:KineticMatrix) m n
  have hs : Scheme.KineticStrips (C/2)
      ((q.record i x k).matrix m n - (1:KineticMatrix) m n) k := by
    refine ⟨i.last,hk.le,z,?_,?_,?_⟩
    · simp only [z,matrixAt,if_pos hk]
    · simp [z,matrixAt]
    · intro l hl hu
      unfold z
      rw [sub_sub_sub_cancel_right]
      have hp := scale_pos l
      refine ((h.2 l (hjk.trans hl) hu).entry hmn).trans ?_
      refine (div_le_div_of_nonneg_left hC.le (mul_pos hp (by norm_num : (0:ℝ) < 2))
        (lengthAt_succ hu).1).trans_eq ?_
      ring
  simpa only [mul_div_cancel₀ C (by norm_num : (2:ℝ) ≠ 0)] using hs.bound (half_pos hC)

theorem SinglePath.near {q : Chart} {u : ℝ} (h : q.SinglePath u)
    {R : ℝ} (hR : 0 < R) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      ∀ k ∈ Finset.Ico j i.last,
        matrixCube (q.record i ((q.plan i).base+i.width*b) k).matrix ε := by
  obtain ⟨C,δ,hC,-,hp⟩ := h.propagate hR
  filter_upwards [hp,scale_tendsto.eventually (eventually_ge_atTop (C/ε))] with j hj hscale
  filter_upwards [hj] with i hi
  intro b hb k hk
  obtain ⟨hjk,hu⟩ := Finset.mem_Ico.mp hk
  have hc : C / scale k ≤ ε := by
    rw [div_le_iff₀ (scale_pos k),mul_comm]
    exact (div_le_iff₀ he).mp (hscale.trans (scale_mono hjk))
  intro m n
  exact ((hi b hb).matrix_bound hC hjk hu m n).trans hc

end Critical.Trajectory.Chart

