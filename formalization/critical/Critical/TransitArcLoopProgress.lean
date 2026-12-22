import Critical.TransitArcLoopScale
import Critical.TransitArcLoopRelative

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


open Set
variable {N σ r y : ℝ} {Y F : ℕ → ℝ → ℂ} {i j : ℕ} {tick : ℕ → ℝ}

theorem advance_loop (l : I) (hn : 0 < N) (hs : 0 < σ)
    (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u))
    (hf : Each tick i j r y (fun n u => ‖F n u‖ ≤ limitAt N σ r u l/4 + ‖Y n u‖/4))
    (h₀ : ‖Y i r‖ ≤ limitAt N σ r r l/4)
    (hj : relativeJumps tick Y i j (fun u => limitAt N σ r u l) ≤ 1/4) :
    Each tick i j r y (fun n u => damping (radiusTime u) l * ‖Y n u‖ ≤
      pairSize N σ r u * weight (radiusTime u) l) := by
  have ha : Rising (fun u => limitAt N σ r u l) :=
    ⟨fun _ => limitAt_pos hn hs _ _ _,fun _ _ h => limitAt_mono hn hs _ _ h⟩
  intro n hn' t ht hu
  rw [mul_comm,← le_div_iff₀ (damping_pos _ _)]
  exact ha.control hm hi hd hf h₀ hj n hn' t ht hu

end Critical.Tangent.Cubic.Feed
