import Critical.SeedWork
import Critical.SeedMass
import Critical.SeedNear
import Critical.SeedDefect
import Critical.StayScreen

/-! Local mask estimates supply the terminal and recorded spectra
simultaneously. The clipping threshold can be enlarged before any
constants of the local tests are chosen. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology FirstContact
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) {β : ℝ}

structure CellTests (B : ℝ) (s : Seed.Plan β) : Prop where
  terminal : ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Seed.Physical φ W s q.L B i (parameter (q.model φ W) i b)
  recorded : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ W) i b
      q.valid i x k → Seed.Recorded φ W s B (q.point k (q.record i x k))

structure CellScreen (ρ β : ℝ) : Prop where
  continuation : q.Continuation φ W u
  tests : q.RawContacts φ W u
    (fun f R g K δ => Nonempty (FirstContact.KernelEvidence φ W f R g K δ)) (Outer.threshold φ)
  speed : ρ ≤ q.rate
  cells : ∃ᶠ B in atTop, ∃ s : Seed.Plan β, q.CellTests φ W u B s

variable {q φ W u} {ρ : ℝ}

theorem CellScreen.prefix (h : q.CellScreen φ W u ρ β) (hp : q.SinglePath u) :
    Nonempty (q.PrefixScreen φ W u ρ β) := by
  obtain ⟨B,⟨s,hc⟩,hb⟩ := (h.cells.and_eventually (Seed.ready (β := β) φ W q.hL)).exists
  obtain ⟨T,hT⟩ := hb s
  have he : 0 < 2*β/1000 := by have := s.beta; positivity
  refine ⟨⟨h.continuation,h.tests,h.speed,s.setup.C,s.setup.large,?_,?_⟩⟩
  · intro R hR
    filter_upwards [hc.terminal R hR,h.continuation.mass_below
      (add_pos_of_nonneg_of_pos q.hL zero_lt_one) R hR,Seed.limit T,Seed.defect he]
      with i hi hm hs hx
    intro b hb'
    exact (hi b hb').layers (hT _ hs.1 i hs.2.1 hs.2.2.1 hs.2.2.2) (hm b hb') hx
  · intro R hR
    filter_upwards [hc.recorded R hR,hp.near hR (by norm_num : (0:ℝ) < 1/16),
      hp.defect hR he,Seed.record_limit T] with j hj hm hd ht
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
