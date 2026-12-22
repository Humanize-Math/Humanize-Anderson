import Critical.LocalShort
import Critical.ShortPatch

/-! Section 13 on the fixed chart. Both screened radii are on the
physical band. The uniform lower bound comes from low frequencies
of the cube of the actual heat profile. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Modes ShortTest
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

def ExpansionTests : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 m) →
    ∃ (r ξ : ℝ) (v : BandLimits ξ) (hr : 0 < r)
      (l : Loss) (δ B K ρ : ℝ),
      18*r < (q.rate/2)/2 ∧ r < 1 ∧ 50*v.β < r ∧ ξ ≤ r ∧
      0 < δ ∧ 0 ≤ K ∧ 0 < ρ ∧ ∀ᶠ j in atTop,
        ∀ᶠ n in atTop, let z := q.testPoint (i n) (a n) j
        ∃ layers : (q.point j z).Layers φ W v.C v.β,
          ∀ hp : Record.Parameters φ W (q.point j z) v.β v.a,
            Nonempty (ExpansionData (q.band φ W v j z layers hp)
              (Real.exp_pos (-r*scale j)) (Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (scale_pos j).le))
              z l δ B K ρ)

variable {q φ W u}

theorem ExpansionTests.localTests (h : q.ExpansionTests φ W u) : q.LocalTests φ W u := by
  intro i a m hi ha
  obtain ⟨r,ξ,v,hr,l,δ,B,K,ρ,hs,hr',ht,hx,hd,hK,hρ,hj⟩ := h i a m hi ha
  have he := small_error lowerHeat_pos hρ K
  have hp := eventually_paid (δ := δ) (show v.β < r by linarith only [v.positive,ht]) K
  refine ⟨r,ξ,v,hr,l,δ,B,32*momentCost K,signalSize lowerHeat ρ,hs,hr',ht,hx,hd,
    mul_pos (by norm_num) (momentCost_pos hK),signalSize_pos lowerHeat_pos hρ,?_⟩
  filter_upwards [hj,scale_tendsto.eventually he,scale_tendsto.eventually hp] with j hj' he' hp'
  filter_upwards [hj'] with n hn
  obtain ⟨layers,hdata⟩ := hn
  exact ⟨layers,fun h => (hdata h).some.localData rfl hK hρ he' hp'⟩

end Critical.Trajectory.Chart
