import Critical.SeedNear

/-! Uniform kinetic control needs only the already travelled portion of
a path. No restriction is placed on its displacement. -/
noncomputable section
namespace Critical.Trajectory.Chart
open Filter Topology TwoLoop Modes
set_option maxHeartbeats 300000

def SuffixAdj (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) (K δ c : ℝ) : Prop :=
  ∀ l, j ≤ l → l < i.last → q.Adjacent i x l K δ c

theorem suffix_propagation (q : Chart) {K δ c : ℝ} (u : ℝ)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hu : δ < 1/4) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ x n, j ≤ n → q.SuffixAdj i x n K δ c → q.Propagation C δ i x n := by
  obtain ⟨A,_,ha⟩ := q.anchored_constants (u := u)
  let D := max K (max A (12*(1+4*K^2)))
  have hk : K ≤ D := le_max_left _ _
  have hw : 12*(1+4*K^2) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have he : A ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have ht := scale_tendsto.eventually
    ((RangeOK.eventually hK hk hδ hu).and (SwitchOK.eventually hK hδ hu hc))
  obtain ⟨m,hm⟩ := eventually_atTop.1 ht
  have hp := zero_lt_one.trans_le ((hK.trans hk).trans (Endpoint.charge_ge (hK.trans hk)))
  refine ⟨4*Endpoint.charge D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop m] with j hj
  filter_upwards [ha] with i hi
  intro x n hn hr
  have hstep (l : ℕ) (hl : n ≤ l) (hu' : l < i.last) :
      q.ClockStep i x l (4*Endpoint.charge D * scale l ^ (-δ)) ∧
      MatrixStep (q.matrixAt i x l) (q.matrixAt i x (l+1))
        (4*Endpoint.charge D / lengthAt i (l+1)) := by
    have hb : q.PhysicalBounds i x l A := hi x l hu'
    have hh := hm l ((hj.trans hn).trans hl)
    exact (hr l hl hu').step hu' hK hk hw hδ hu hh.1 hh.2 (hb.mono he)
  exact ⟨fun l hl hk => (hstep l hl hk).1,fun l hl hk => (hstep l hl hk).2⟩

end Critical.Trajectory.Chart
