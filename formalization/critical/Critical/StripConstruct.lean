import Critical.StripSpeed

/-! Construction of an entire chain from nearby admissible directions.
The same compactly supported smooth field is reused on every piece
within a strip. All estimates on the kinetic projection are global. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}

open Lifts Chart

namespace Grid
variable [CompleteSpace E] [FiniteDimensional ℝ E] {N K δ c : ℝ}

theorem construct (π : E →L[ℝ] MatrixData)
    (s : ℕ → Sensors E) (D : ℕ → Set (ℝ × E × E))
    (hK : 1280 ≤ K) (hN : 1 ≤ N) (hδ : 0 < δ) (hc : 0 < c) (hL : 2*K ≤ N)
    (ha : -4*N ≤ a) (hab : a ≤ b) (hb : b ≤ -N)
    (hs : ∀ n, activeStrip N n → IsCompact (D n) ∧
      (s n).LocalChoice (D n) (velocities π (moveCost K N δ))) :
    ∃ (p : Grid a b) (v : ℕ → StripField E), 0 < p.n ∧
      (∀ j < p.n, (v (p.label j)).Smooth ∧ (s (p.label j)).Works (D (p.label j)) (v (p.label j))) ∧
      (∀ x, (p.schedule v).Budget π x K N δ c) ∧
      ∀ x j, j < p.n → ∀ t ∈ (p.schedule v).arc j,
        dist (π ((p.schedule v).piece x j t)) (π ((p.schedule v).node x j))
          ≤ (1/(p.label j:ℝ)^4)/2 := by
  obtain ⟨p,hp,hn⟩ := bounded hN ha hab hb
  have hk : 0 < K := by linarith
  have hv : 0 ≤ moveCost K N δ := by unfold moveCost; positivity
  have hu : moveCost K N δ ≤ 1/2 := by
    have hh := (Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr
      (show 0 ≤ 2*δ by positivity))).trans_eq (Real.rpow_zero N)
    unfold moveCost
    rw [div_le_iff₀ (by positivity)]
    linarith only [hL,mul_le_of_le_one_right hk.le hh]
  have hz : (0:E) ∈ velocities π (moveCost K N δ) := by
    simpa only [velocities,mem_setOf_eq,map_zero,norm_zero] using hv
  have he (n) : ∃ v : StripField E, activeStrip N n →
      v.Smooth ∧ (∀ x, v.joint x ∈ velocities π (moveCost K N δ)) ∧ (s n).Works (D n) v := by
    by_cases h : activeStrip N n
    · obtain ⟨hD,h₀⟩ := hs n h
      obtain ⟨v,hv⟩ := (s n).choose_field hD (velocities_convex _ _) hz h₀
      exact ⟨v,fun _ => hv⟩
    have hj := p.active (j := 0) ha hb hp
    obtain ⟨hD,h₀⟩ := hs _ hj
    obtain ⟨v,-⟩ := (s _).choose_field hD (velocities_convex _ _) hz h₀
    exact ⟨v,fun ht => (h ht).elim⟩
  choose v h using he
  have hh (j) (hj : j < p.n) := h _ (p.active ha hb hj)
  have he' (x : E) : (p.schedule v).Budget π x K N δ c := by
    refine ⟨by linarith only [ha,hb,hN],hn.trans (mul_le_mul_of_nonneg_right hK
      (by positivity)),?_,hc⟩
    intro j hj t _
    exact (hh j hj).2.1 (t,(p.schedule v).piece x j t,(p.schedule v).node x j)
  exact ⟨p,v,hp,fun j hj => ⟨(hh j hj).1,(hh j hj).2.2⟩,he',
    fun x _ hj _ ht => p.close v π x (he' x).speed hu hj ht⟩

end Grid
end Critical.Trajectory
