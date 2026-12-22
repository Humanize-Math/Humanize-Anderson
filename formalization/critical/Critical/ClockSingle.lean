import Critical.ClockAdjacent
import Critical.ChartPairs

/-!
§10. Choose the large scale once for every bounded set of translated
masses. No estimates need be assumed for the initial dyadic indices.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open Filter Topology TwoLoop
set_option maxHeartbeats 540000

def SinglePath (q : Chart) (u : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K δ c : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ < 1/4 ∧ 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ R →
      let x := (q.plan i).base + i.width*a
      ∀ l, j ≤ l → l < i.last → q.Adjacent i x l K δ c

theorem SinglePath.propagate {q : Chart} {u : ℝ} (h : q.SinglePath u)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ R →
        q.Propagation C δ i ((q.plan i).base + i.width*a) j := by
  obtain ⟨K,δ,c,hK,hδ,hu,hc,hr⟩ := h R hR
  obtain ⟨A,_,ha⟩ := q.anchored_constants (u := u)
  let D := max K (max A (12*(1+4*K^2)))
  have hk : K ≤ D := le_max_left _ _
  have hw : 12*(1+4*K^2) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have he : A ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have ht := scale_tendsto.eventually
    ((RangeOK.eventually hK hk hδ hu).and (SwitchOK.eventually hK hδ hu hc))
  obtain ⟨m,hm⟩ := eventually_atTop.1 ht
  have hp := zero_lt_one.trans_le ((hK.trans hk).trans (Endpoint.charge_ge (hK.trans hk)))
  refine ⟨4*Endpoint.charge D,δ,by positivity,hδ,?_⟩
  filter_upwards [hr,eventually_ge_atTop m] with j hj hj'
  filter_upwards [hj,ha] with i hi hi'
  intro a hab
  let x := (q.plan i).base + i.width*a
  have hstep (l : ℕ) (hl : j ≤ l) (hu' : l < i.last) :
      q.ClockStep i x l (4*Endpoint.charge D * scale l ^ (-δ)) ∧
      MatrixStep (q.matrixAt i x l) (q.matrixAt i x (l+1))
        (4*Endpoint.charge D / lengthAt i (l+1)) := by
    have hb : q.PhysicalBounds i x l A := hi' x l hu'
    have hh := hm l (hj'.trans hl)
    exact (hi a hab l hl hu').step hu' hK hk hw hδ hu hh.1 hh.2 (hb.mono he)
  exact ⟨fun l hl hk => (hstep l hl hk).1,fun l hl hk => (hstep l hl hk).2⟩

end Critical.Trajectory.Chart
