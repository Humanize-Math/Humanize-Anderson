import Critical.SeedPrefix

/-! Spectral estimates from one clipping parameter shared by the
terminal and recorded physical points. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {β B K : ℝ} (s : Seed.Plan β)

def SeedRange (β L B : ℝ) : Prop :=
  ∀ s : Seed.Plan β, ∃ T : ℝ, ∀ N ≥ T, ∀ i : Cutoff, N ≤ i.length →
    i.length ≤ 2*N → i.strength ≤ 2*Real.pi → Seed.Ready φ W s L B N i

theorem seed_range {L : ℝ} (hL : 0 ≤ L) :
    ∀ᶠ B in atTop, SeedRange φ W β L B := Seed.ready φ W hL

variable {q φ W u s} {ρ : ℝ}

theorem CellTests.screen (hc : q.CellTests φ W u B s)
    (hb : SeedRange φ W β q.L B) (hp : q.SinglePath u)
    (h : q.Continuation φ W u)
    (he : q.RawContacts φ W u
      (fun f R g K δ => Nonempty (KernelEvidence φ W f R g K δ)) (Outer.threshold φ))
    (hr : ρ ≤ q.rate) :
    Nonempty (q.PrefixScreen φ W u ρ β) := by
  obtain ⟨T,hT⟩ := hb s
  have he' : 0 < 2*β/1000 := by have := s.beta; positivity
  refine ⟨⟨h,he,hr,s.setup.C,s.setup.large,?_,?_⟩⟩
  · intro R hR
    filter_upwards [hc.terminal R hR,h.mass_below
      (add_pos_of_nonneg_of_pos q.hL zero_lt_one) R hR,Seed.limit T,Seed.defect he']
      with i hi hm hs hx
    intro b hb'
    exact (hi b hb').layers (hT _ hs.1 i hs.2.1 hs.2.2.1 hs.2.2.2) (hm b hb') hx
  · intro R hR
    filter_upwards [hc.recorded R hR,hp.near hR (by norm_num : (0:ℝ) < 1/16),
      hp.defect hR he',Seed.record_limit T] with j hj hm hd ht
    filter_upwards [hj,hm,hd,ht] with i hi hm' hd' ht'
    intro b hb' k hk
    let x := parameter (q.model φ W) i b
    let p := q.point k (q.record i x k)
    have hlen : p.i.length = scale k := p.size.length
    intro _ hv
    exact (hi b hb' k hk hv).layers
      (hT _ (ht' k hk) p.i hlen.ge (by linarith only [hlen,scale_pos k]) p.size.strength)
      (hm' b hb' k hk) (hd' b hb' k hk)

end Critical.Trajectory.Chart
