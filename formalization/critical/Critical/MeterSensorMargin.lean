import Critical.AnnulusFrozenCompare

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance lockedMarginInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}


/-- For a probe score below 2H on the decision symbol, this is a
sufficient threshold for the physical symbol. -/
def margin (H : ℝ) := 17/16 * (H + 1/2)

theorem margin_pos {H : ℝ} (h : 0 < H) : 0 < margin H := by unfold margin; positivity

theorem margin_cap {H : ℝ} (h : H ≤ 104) : margin H ≤ 112 := by
  unfold margin
  linarith

theorem compare_margin (a : HeatSymbol) (hd : 0 < δ) (hu : δ ≤ 1/8) (ht : 0 < t)
    (q : Sample Z) {z : Z} (hg : Screen.Lower a (Screen.form (q.A z)) t δ)
    (v : Probes) {R H : ℝ} {y : UnitTorus}
    (h : Screen.rayleigh (pick hd hu a) (Screen.form (q.A z)) t (testing w y) < 6*δ ∧
      v.run q (pick hd hu a) t R z y < 2*H) :
    Screen.rayleigh a (Screen.form (q.A z)) t (testing w y) ≤ 7*δ ∧
      v.run q a t R z y ≤ 2*margin H := by
  refine ⟨le_of_not_gt (fun hh => not_le_of_gt h.1
    ((above hd hu a).ray ht (by positivity) (show 6*δ ≤ _ by linarith only [hh,hd]))),?_⟩
  refine score_upper _ (fun k => ?_)
  refine (compare_reading a hd hu ht hg (testing R y) (v.p k y)).trans ?_
  unfold margin
  linarith only [h.2,v.test q (pick hd hu a) t R (ω:=z) (y:=y) k]

end Critical.Shield.Frozen
