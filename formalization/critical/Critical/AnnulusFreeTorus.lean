import Critical.AnnulusFreeCovers
import Critical.SeedPacking
import FixedMass.ScreeningCellColouring

/-! The auxiliary covering and the two separate palettes for a translated
grid. Their sizes will not depend on the ultraviolet scale. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance annularFreeCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem overlap {w : ℝ} (p : Seed.Cover w) (hw : 0 < w) (hu : w ≤ 1) (z : UnitTorus) :
    (tags p.center w z).card ≤ 7^4 := by
  classical
  have ht := p.overlap hw hu (show (0:ℝ)<3 by norm_num) z
  simp only [Set.indicator,mem_ball,Finset.sum_boole] at ht
  change ((tags p.center w z).card:ℝ) ≤ _ at ht
  norm_num at ht ⊢
  exact_mod_cast ht

theorem translated {n b : ℕ} (hn : 0 < n) :
    ∃ c : (Fin 4 → Fin n) → Fin ((2*b+1)^4), ∀ z : UnitTorus,
      ∀ i j, i ≠ j → c i = c j →
        (b:ℝ)/(n:ℝ) < dist (z + unitScreeningGridCentre n i) (z + unitScreeningGridCentre n j) := by
  obtain ⟨c,hc⟩ := exists_unitScreeningGrid_colouring hn b
  refine ⟨c,fun z i j h h' => ?_⟩
  rw [dist_add_left]
  exact hc i j h h'

end Critical.Tangent.FreeSum
