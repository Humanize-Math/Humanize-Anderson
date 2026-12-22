import PaperAlignment.PhysicalRay

/-! The direction is chosen once for the whole family of measurements.
Neither the shooting problem nor its solution depends on the measurement index. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Pivot
open Tangent Trajectory Trajectory.Body Filter Set Topology
set_option maxHeartbeats 480000
variable {C N : ℝ} (a : Pivot C N) {p : StripPoint}

theorem T_testdir (s : Sensors Body) (hg : p.2.1.2.1 = a.p.g)
    (hl : ∀ i, p ∈ s.use i → NearLip (s.read i) p)
    (hr : ∀ ρ, a.hit ρ → a.move ρ ∈ s.good p) :
    ∃ ρ : Body, a.hit ρ ∧
      (a.series ρ).m a.p.J = 0 ∧ (a.series ρ).z a.p.J = 0 ∧ (a.series ρ).v a.p.J = 0 ∧
      |(a.forward ρ).2.1 + a.d*(a.p.g^2)^2| ≤
        Tangent.cost C*(a.p.g^2)^2*N^(-1/200:ℝ) ∧
      ‖(a.forward ρ).2.2‖ ≤ 184*(1+C)*a.p.g^2*N^(-1/200:ℝ) ∧
      |(a.forward ρ).1| * a.p.s 0 ^ 2 ≤ |a.shift| * a.p.s 0 ^ 2 +
        184*(1+C)*a.p.g^2*N^(-1/200:ℝ) ∧
      (∀ j ≤ a.p.J, (a.series ρ).D j ≤ 4*(1+C)*(a.p.g*N^(-1/50:ℝ))*
        (a.p.s 0/a.p.s j)^(1/4:ℝ)) ∧
      ∀ i, p ∈ s.use i →
        Filter.limsup (fun u : ℝ => dist (s.read i (physicalRay p (a.forward ρ) u))
          (s.read i p) / |u|) (𝓝[≠] 0) ≤ s.rate i := by
  obtain ⟨ρ,⟨he,hm,hz,hv,hq,hG,hs,hD⟩,_⟩ := a.T_decay
  refine ⟨ρ,he,hm,hz,hv,hq,hG,hs,hD,?_⟩
  intro i hi
  have hp := hg.symm ▸ a.p.coupling
  have hh := physical_pointtest (p := p) hp (hl i hi) ((hr ρ he).2 i hi)
  rw [hg] at hh
  rw [a.signs ρ]
  exact hh

end Critical.Shield.Method.Vary.Pivot
