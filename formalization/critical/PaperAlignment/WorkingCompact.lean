import PaperAlignment.WorkingRegion

/-! Working parameters in the fixed kinetic cube of the manuscript. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Trajectory.FirstContact Trajectory.Body Method.Vary
open scoped FixedMass NNReal InnerProductSpace Matrix
set_option maxHeartbeats 890000
set_option maxRecDepth 3200

namespace Working
variable {β L J c g q x₀ r : ℝ} {M D : KineticMatrix}

variable {A R : ℕ → KineticMatrix} {n : ℕ → ℕ}

theorem extract_matrix (hA : ∀ i, matrixCube (A i) (1/128))
    (hS : ∀ i a b, A i a b = A i b a) :
    ∃ (ρ : ℕ → ℕ) (Q : KineticMatrix), StrictMono ρ ∧
      matrixCube Q (1/128) ∧ (∀ i j, Q i j = Q j i) ∧ Tendsto (A ∘ ρ) atTop (𝓝 Q) := by
  let f (i : ℕ) := kinetic (raw 0 1 (A i))
  have hf (i : ℕ) : f i ∈ Metric.closedBall (0 : Lifts.MatrixData) (1/128) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply kinetic_cube_iff.mpr
    rw [raw_matrix (hS i)]
    exact hA i
  obtain ⟨y,hy,ρ,hρ,hh⟩ := (isCompact_closedBall _ _).tendsto_subseq hf
  let z : Trajectory.Body := (0,0,y)
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  refine ⟨ρ,G z,hρ,cube z hy,Trajectory.Body.symm z,?_⟩
  have ht : Tendsto (fun i => ((0,0,f (ρ i)) : Trajectory.Body)) atTop (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hh)
  change Tendsto (fun u i j => A (ρ u) i j) atTop (𝓝 (fun i j => G z i j))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  refine ((continuous_G i j).continuousAt.tendsto.comp ht).congr' (.of_forall fun l => ?_)
  exact congrArg (fun U : KineticMatrix => U i j)
    (raw_matrix (c := 0) (q := 1) (hS (ρ l)))

theorem extract_pair (hn : Tendsto n atTop atTop) (hp : ∀ i, Pair (n i) (A i) (R i)) :
    ∃ (ρ : ℕ → ℕ) (F : KineticMatrix), StrictMono ρ ∧ F.det ≠ 0 ∧
      matrixCube (Fᵀ*F) (1/128) ∧ Tendsto (A ∘ ρ) atTop (𝓝 (Fᵀ*F)) ∧
      Tendsto (R ∘ ρ) atTop (𝓝 (Fᵀ*F)) := by
  obtain ⟨ρ,Q,hρ,hq,hs,hh⟩ := extract_matrix (A := A) (fun i => (hp i).physical)
    (fun i => (hp i).symm)
  obtain ⟨F,rfl⟩ := TwoLoop.Quadrature.gram (small_cube hq) hs
  refine ⟨ρ,F,hρ,Anisotropic.gram_nonsingular (small_cube hq),hq,hh,?_⟩
  have ht := (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0) |>.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (hn.comp hρ.tendsto_atTop))).inv_tendsto_atTop
  change Tendsto (fun u i j => R (ρ u) i j) atTop (𝓝 (fun i j => (Fᵀ*F) i j))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hh i) j)
  refine h.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun l => ?_) ht)
  rw [Real.dist_eq]
  exact (hp (ρ l)).near i j

end Working
end Critical.Shield.Prescribed
