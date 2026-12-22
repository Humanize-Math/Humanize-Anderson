import Critical.TransitArcScalarPole
import Critical.TransitArcLoopTiles

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered


open Warm
variable (s : ℝ) (p q : ι → I) (l m k : I) (S : Finset ι)

def tube [Fintype ι] (s : ℝ) (p q : ι → I) :=
  ∏ i, leg s (p i)*leg s (q i)

theorem tube_put :
    tube s (put p l S) (put q m S) =
      leg s l * leg s m * ∏ i ∈ S, leg s (p i)*leg s (q i) := by
  rw [tube,Fintype.prod_option,← Finset.prod_attach S (fun i => leg s (p i)*leg s (q i))]
  rfl

theorem tube_more :
    tube s (more p l k S) (more q k m S) =
      leg s l * leg s k * tube s (put p k S) (put q m S) := by
  rw [tube,Fintype.prod_option]
  rfl

variable [Fintype ι] (i : ι)

theorem tube_pos : 0 < tube s p q :=
  Finset.prod_pos fun _ _ => mul_pos (leg_pos _ _) (leg_pos _ _)

theorem tube_erase :
    tube s p q = leg s (p i) * leg s (q i) *
      ∏ j ∈ hierarchyRemaining i, leg s (p j)*leg s (q j) := by
  unfold tube
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem tube_double :
    tube s (more p (p i) k (hierarchyRemaining i)) (more q k (q i) (hierarchyRemaining i)) =
      tube s p q * shade s k := by
  rw [tube_more,tube_put,tube_erase s p q i,shade]
  ring

variable [DecidableEq ι]

theorem tube_pair (hs : S ⊆ hierarchyRemaining i) :
    tube s (put p (p i) S) (put q k S) *
      tube s (put p k (hierarchyRemaining i \ S)) (put q (q i) (hierarchyRemaining i \ S)) =
    tube s p q * shade s k := by
  let f := fun j => leg s (p j)*leg s (q j)
  rw [tube_put,tube_put,tube_erase s p q i,shade,← Finset.prod_sdiff hs (f:=f)]
  dsimp only [f]
  ring

end Ordered
end Critical.Tangent.Cubic
