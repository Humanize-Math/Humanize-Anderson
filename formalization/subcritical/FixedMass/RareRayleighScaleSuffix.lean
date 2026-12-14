import FixedMass.RareRayleighScales
import FixedMass.RareWeakLimitTesting

/-! Changing the fixed base scale preserves the geometric observation
sequence and the iterated order of limits. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

namespace FixedMass
namespace RareRayleighScales

theorem tendsto_rareScale_suffix_atTop (b : ℕ) : Tendsto (fun j : ℕ => b+j) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  exact (eventually_ge_atTop N).mono fun j hj => hj.trans (Nat.le_add_left _ _)

def suffix (d : RareRayleighScales) (b : ℕ) : RareRayleighScales where
  L := d.L
  τ j := d.τ (b+j)
  η j := d.η (b+j)
  hL₀ := d.hL₀
  hτ₀ j := d.hτ₀ (b+j)
  hη₀ j := d.hη₀ (b+j)
  hη₁ j := d.hη₁ (b+j)
  hL := d.hL
  hη := d.hη.comp (tendsto_rareScale_suffix_atTop b)
  hs j := d.hs (b+j)

theorem tendsto_rareIteratedLimit_suffix (b : ℕ) :
    Tendsto (fun p : ℕ × ℕ => (b+p.1,p.2)) rareIteratedLimit rareIteratedLimit := by
  refine tendsto_def.2 fun S hS => ?_
  exact Filter.eventually_curry_iff.2
    ((tendsto_rareScale_suffix_atTop b).eventually (Filter.eventually_curry_iff.1 hS))

end RareRayleighScales
end FixedMass
