import PaperAlignment.FormUnitDilation
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! A weak operator limit can be tested on strongly convergent pairs.
Use uniform boundedness twice to avoid any extra bound on the sample. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000

def Weak (T : ℕ → Op) (U : Op) :=
  ∀ f g : H, Tendsto (fun n => ⟪T n f,g⟫_ℝ) atTop (𝓝 ⟪U f,g⟫_ℝ)

variable {T : ℕ → Op} {U : Op}

theorem Weak.bound (h : Weak T U) : ∃ C, ∀ n, ‖T n‖ ≤ C := by
  apply banach_steinhaus
  intro f
  let V (n : ℕ) := InnerProductSpace.toDual ℝ H (T n f)
  have hh (g : H) : ∃ C, ∀ n, ‖V n g‖ ≤ C := by
    obtain ⟨C,hC⟩ := (h f g).norm.bddAbove_range
    exact ⟨C,fun n => hC (mem_range_self n)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus hh
  exact ⟨C,fun n => by simpa only [V,LinearIsometryEquiv.norm_map] using hC n⟩

theorem Weak.moving (h : Weak T U) {f g : ℕ → H} {x y : H}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun n => ⟪T n (f n),g n⟫_ℝ) atTop (𝓝 ⟪U x,y⟫_ℝ) := by
  obtain ⟨C,hC⟩ := h.bound
  have he (n : ℕ) (u v : H) : ‖⟪T n u,v⟫_ℝ‖ ≤ C*‖u‖*‖v‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) (norm_nonneg _))
  have hf' : Tendsto (fun n => ‖x-f n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := x)).sub hf).norm
  have hg' : Tendsto (fun n => ‖y-g n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := y)).sub hg).norm
  have ht : Tendsto (fun n => C*‖x-f n‖*‖y‖ + C*‖f n‖*‖y-g n‖) atTop (𝓝 0) := by
    simpa using ((hf'.const_mul C).mul_const ‖y‖).add ((hf.norm.const_mul C).mul hg')
  refine (h x y).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht)
  rw [dist_eq_norm,show ⟪T n x,y⟫_ℝ - ⟪T n (f n),g n⟫_ℝ =
      ⟪T n (x-f n),y⟫_ℝ + ⟪T n (f n),y-g n⟫_ℝ by
    rw [map_sub,inner_sub_left,inner_sub_right]; ring]
  exact (norm_add_le _ _).trans (add_le_add (he n _ _) (he n _ _))

end Critical.Form.Units
