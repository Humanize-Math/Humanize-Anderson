import Critical.AnnulusActiveChord
import Critical.SpatialFourthGaussian

/-! Simultaneous movement of the filtered score and the independent jitter. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ContinuousMap
local instance spatialFourthFreshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


namespace Chord

variable {a b e f : ℕ → C(UnitTorus,ℝ)} {x y u v : C(UnitTorus,ℝ)} {θ : ℕ → ℝ}

def jitterSlope (u x v : C(UnitTorus,ℝ)) : C(UnitTorus,ℝ) :=
  activateRate u x (vary j₀ (j₀_smooth.of_le (by simp)) u v)

theorem inactive_slope (u x v : C(UnitTorus,ℝ)) (z : UnitTorus) (h : activate u x z = 0) :
    jitterSlope u x v z = 0 := by
  let a := x z + j₀ (u z)
  have he : ψ a = 0 := h
  have hm : IsLocalMin ψ a :=
    .of_forall fun y => he.le.trans (ψ_range y).1
  change fderiv ℝ ψ a _ = 0
  rw [hm.fderiv_eq_zero,ContinuousLinearMap.zero_apply]

theorem active_pair (h : Chord θ a b x y) (d : Chord θ e f u v) :
    Chord θ (fun n => activate (e n) (a n)) (fun n => activate (f n) (b n))
      (activate u x) (activateRate u x y + jitterSlope u x v) := by
  have hj : ContDiff ℝ 1 j₀ := j₀_smooth.of_le (by simp)
  have he := d.scalar j₀ hj
  have hh : Chord θ (fun n => a n+compose j₀ hj (e n)) (fun n => b n+compose j₀ hj (f n))
      (x+compose j₀ hj u) (y+vary j₀ hj u v) := by
    refine ⟨h.ne,h.fst.add he.fst,h.snd.add he.snd,?_⟩
    refine (h.vel.add he.vel).congr fun n => ?_
    rw [add_sub_add_comm,smul_add]

  have heq : activateRate u x y + jitterSlope u x v =
      vary ψ (ψ_smooth.of_le (by simp)) (x+compose j₀ hj u) (y+vary j₀ hj u v) := by
    ext1 z
    change fderiv ℝ ψ (x z + j₀ (u z)) (y z) +
      fderiv ℝ ψ (x z + j₀ (u z)) (fderiv ℝ j₀ (u z) (v z)) =
      fderiv ℝ ψ (x z + j₀ (u z)) (y z + fderiv ℝ j₀ (u z) (v z))
    rw [map_add]
  rw [heq]
  exact hh.scalar ψ (ψ_smooth.of_le (by simp))

end Chord
end Critical.Shield
