import Critical.ContactCriteria

/-! A common length threshold suffices for all initial Hamiltonians
in the clock corridor, including their stopping radii. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm
variable [StandardBorelSpace Ω] [Nonempty Ω]

def EvidenceOn (L B K : ℝ) (f : UnitTorusL2) (N : ℝ) : Prop :=
  ∀ p : Record.Point N L, matrixCube p.G (1/16) → m.Hit W φ q B K p →
    ∀ R, R =ᵐ[(Seed.product P : Measure (ℕ → Ω))] RecordContour.original p φ (Seed.copy W 0) →
      Nonempty (KernelEvidence φ (Seed.copy W 0) f R p.g K β)

theorem at_large_lengths (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {L K : ℝ} (q : Plan β) (m : Method q.setup) (f : UnitTorusL2),
      0 ≤ L → 88 ≤ K → q.setup.loss.K ≤ K → β ≤ 10*q.δ →
      2*Real.exp (1/2)+1+auxCost f (contactBound β) ≤ K →
      Trajectory.RealProbe f → MovingProbes m → m.ReadyBasis φ (L+1) B →
    ∀ᶠ N in atTop, m.EvidenceOn W φ q L B K f N := by
  obtain ⟨B₀,_,h₀⟩ := start_large (β := β) φ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop B₀,contact_ranges W φ] with B hB hb
  intro L K q m f hL hK hk hd cost hf hm basis
  have hl : 0 ≤ L + 1 := by positivity
  obtain ⟨T,ht⟩ := h₀ B hB q.setup (L+1) hl
  filter_upwards [eventually_ge_atTop T,hb q m f hl hK basis] with N hN ha
  intro p hp hh R hR
  have lo : N ≤ p.i.length := p.size.length.ge
  have hi : p.i.length ≤ 2*N := by linarith only [p.i.length_pos,p.size.length]
  have hc : Record.Corridor p.i.length p.i := by rw [p.size.length]; exact p.size
  exact m.hit_evidence W φ q p (ht _ hN p.i lo hi p.size.strength) hf basis hm (ha p.i lo hi hc)
    (recorded_principal p hp) hd hk cost hh hR

end Critical.Shield.Method
