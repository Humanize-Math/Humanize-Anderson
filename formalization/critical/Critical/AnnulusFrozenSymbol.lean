import Critical.AnnulusFrozenTrack
import Critical.RadialSymbols

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenSymbolInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {x y : ℝ} {G H : KineticMatrix}

def energy (hd : 0 < δ) (hu : δ ≤ 1/8) (a : HeatSymbol) (t : ℝ) (k : Grid 4) :=
  a.ω k + correctionSymbol t ((pick hd hu a).ω k)

theorem symbol_le (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (ht : 0 < t) (he : 0 ≤ ε)
    (hm : ∀ k, |matrixSymbol G k - matrixSymbol H k| +
        |(pick hd hu (matrixHeat G hG)).ω k - (pick hd hu (matrixHeat H hH)).ω k| ≤
          4*ε*frequency k) (k : Grid 4) :
    energy hd hu (matrixHeat G hG) t k ≤
      (1+8*ε)*energy hd hu (matrixHeat H hH) t k := by
  let g := matrixHeat G hG
  let l := matrixHeat H hH
  have hb := (abs_le.mp (hH.bound (by norm_num) k)).1
  change _ ≤ l.ω k - (1+frequency k) at hb
  have hi : frequency k ≤ 2*energy hd hu l t k := by
    unfold energy
    linarith only [hb,correctionSymbol_pos ht ((pick hd hu l).pos k)]
  have hh : energy hd hu g t k - energy hd hu l t k ≤ 4*ε*frequency k := by
    unfold energy
    rw [add_sub_add_comm]
    exact (add_le_add (le_abs_self _) (corr_step ht ((pick hd hu g).pos k)
      ((pick hd hu l).pos k))).trans (hm k)
  change energy hd hu g t k ≤ (1+8*ε)*energy hd hu l t k
  linarith only [hh,mul_le_mul_of_nonneg_left hi he]

end Critical.Shield.Frozen

