import PaperAlignment.WorkingPair

/-! Working parameters in the fixed kinetic cube of the manuscript. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Trajectory.FirstContact Trajectory.Body Method.Vary
open scoped FixedMass NNReal InnerProductSpace Matrix
set_option maxHeartbeats 890000
set_option maxRecDepth 3200

namespace Working
variable {β L J c g q x₀ r : ℝ} {M D : KineticMatrix}

structure Region (β J L : ℝ) (x : Trajectory.Body) : Prop extends Inside L x where
  bound : |x.1 - 1| ≤ J*x.2.1^2/(Real.exp (-L))^2
  close : |clock x/L - 1| ≤ 2*β/1000
  cube : matrixCube (G x) (1/128)

theorem region (hM : matrixCube M (1/128)) (hm : ∀ i j, M i j = M j i)
    (hL : 0 < L) (hq : 0 < q) (hb : β ≤ 1) (hJ : 0 ≤ J) (hn : 64*J < L)
    (hc : |c-1| ≤ J*q/(Real.exp (-L))^2) (hx : |offset L q M| ≤ 2*β/1000) :
    Region β J L (raw c q M) := by
  have he : |offset L ((Real.sqrt q)^2) M| ≤ 1/4 := by
    rw [Real.sq_sqrt hq.le]; linarith only [hx,hb]
  obtain ⟨hl,hu⟩ := coupling_range hM hL (Real.sqrt_pos.mpr hq) he
  have ha : |c-1| ≤ J*(Real.sqrt q)^2/(Real.exp (-L))^2 := by rwa [Real.sq_sqrt hq.le]
  have hK : matrixCube (G (raw c q M)) (1/128) := by rwa [raw_matrix hm]
  refine ⟨⟨⟨hl.le,hu.le⟩, (mass_range hL hJ hn ⟨hl.le,hu.le⟩ ha).le,
    kinetic_cube_iff.mpr (small_cube hK)⟩,ha,?_,hK⟩
  rw [raw_clock hm hq]
  exact hx

theorem pair_region (hβ : 0 < β) (hb : β ≤ 1)
    (hJ : 0 ≤ J) (h₀ : x₀ ≤ β/1000) :
    ∀ᶠ n : ℕ in atTop, ∀ {L c q : ℝ} {M D : KineticMatrix},
      (n:ℝ) ≤ L → L ≤ n+1 → Pair n M D → 0 < q →
      |c-1| ≤ J*q/(Real.exp (-L))^2 →
      (|offset L q M| ≤ x₀ ∨ |offset L q D| ≤ x₀) →
      Region β J L (raw c q M) ∧ Region β J L (raw c q D) := by
  filter_upwards [small_error (show 0 < β/1000 by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (64*J))] with n he hn
  intro L c q M D hL _ h hq hc hx
  have hu := h.both he.1 (by linarith only [h₀,hb]) hx.symm
  have hl := lt_of_lt_of_le hn hL
  have hp := lt_of_le_of_lt (by positivity) hl
  have h₁ : x₀ + 24*((n:ℝ)^4)⁻¹ ≤ 2*β/1000 := by linarith only [he.2,h₀]
  exact ⟨region h.physical h.symm hp hq hb hJ hl hc (hu.2.1.trans h₁),
    region h.reference h.symmetric hp hq hb hJ hl hc (hu.2.2.trans h₁)⟩

end Working
end Critical.Shield.Prescribed
