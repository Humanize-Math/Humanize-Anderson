import Critical.RadialSymbols

/-! Continuity of the free screened inverse with both log radius
and principal matrix allowed to vary. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000


structure Path (D : Set ℝ) where
  G : ℝ → KineticMatrix
  cube : ∀ x, matrixCube (G x) (1/8)
  cont : ∀ i j, ContinuousOn (fun x => G x i j) D

namespace Path
variable {D : Set ℝ} (p : Path D)

def ref (x : ℝ) := matrixKinetic (p.G x) (p.cube x)
def symbol (x : ℝ) := matrixHeat (p.G x) (p.cube x)

def difference (x y : ℝ) := ∑ i, ∑ j, |p.G x i j - p.G y i j|

theorem diff_nn (x y : ℝ) : 0 ≤ p.difference x y := by unfold difference; positivity

theorem diff_self (x : ℝ) : p.difference x x = 0 := by simp [difference]

theorem diff_le (x y : ℝ) (i j : Fin 4) :
    |p.G x i j - p.G y i j| ≤ p.difference x y := by
  refine le_trans (b := ∑ k, |p.G x i k - p.G y i k|)
    (Finset.single_le_sum (f := fun k => |p.G x i k - p.G y i k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)) ?_
  exact Finset.single_le_sum (f := fun l => ∑ k, |p.G x l k - p.G y l k|)
    (fun _ _ => by positivity) (Finset.mem_univ i)

theorem diff_cont (y : ℝ) : ContinuousOn (fun x => p.difference x y) D := by
  unfold difference
  apply continuousOn_finset_sum
  intro i _
  exact continuousOn_finset_sum _ (fun j _ => ((p.cont i j).sub continuousOn_const).abs)

private theorem approach {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    {s : Set X} {y : X} {F T : X → E} {h : X → ℝ}
    (ht : Continuous T) (hy : y ∈ s) (hc : ContinuousOn h s) (hz : h y = 0)
    (he : T y = F y) (hu : ∀ z, ‖F z-T z‖ ≤ h z) :
    ContinuousWithinAt F s y := by
  have hx : Tendsto (fun z => ‖T z - T y‖) (𝓝[s] y) (𝓝 ‖T y - T y‖) :=
    ((ht.tendsto y).sub (tendsto_const_nhds (x := T y))).norm.mono_left nhdsWithin_le_nhds
  have hh := (hc y hy).tendsto.add hx
  rw [hz,sub_self,norm_zero,add_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [← he]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun z => (norm_sub_le_norm_sub_add_norm_sub _ (T z) _).trans
      (add_le_add (hu z) le_rfl)) hh

theorem inverse {I : Set ℝ} : ContinuousOn
    (fun z : ℝ × ℝ => green (p.symbol z.1) (radiusTime z.2)) (D ×ˢ I) := by
  intro y hy
  let T (u : ℝ × ℝ) := green (p.symbol y.1) (radiusTime u.2)
  have hc : Continuous T :=
    (continuous_iff_continuousAt.mpr fun x =>
      (deriv_green (p.symbol y.1) x).continuousAt).comp continuous_snd
  have hr : Continuous (fun u : ℝ × ℝ => radiusTime u.2) :=
    (continuous_iff_continuousAt.mpr fun x => (radius_deriv x).continuousAt).comp continuous_snd
  have hd : ContinuousOn (fun u : ℝ × ℝ => p.difference u.1 y.1) (D ×ˢ I) :=
    (p.diff_cont y.1).comp continuous_fst.continuousOn (fun _ h => h.1)
  have hb : ContinuousOn (fun u : ℝ × ℝ => 8*p.difference u.1 y.1*radiusTime u.2)
      (D ×ˢ I) := (continuousOn_const.mul hd).mul hr.continuousOn
  refine approach hc hy hb ?_ rfl ?_
  · rw [p.diff_self,mul_zero,zero_mul]
  intro z
  exact green_le (p.cube z.1) (p.cube y.1) (Alarm.Mass.pos z.2)
    (p.diff_nn _ _) (p.diff_le _ _)

end Path

end Critical.Shield.VaryMatrix
