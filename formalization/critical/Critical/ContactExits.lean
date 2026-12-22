import Critical.ContactPrefix
import Critical.ContactTerminal

/-! A condition independent of the test vector. At a failed step we
only ask for the first contact estimates when the starting mass of
that step is in the physical box. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {β B K : ℝ} (s : Seed.Plan β) (m : Method s.setup)

def ExitsAt (B C K : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (q.plan i).Safe (q.plan i).base → ∀ a,
      let d := q.model φ (Seed.copy W 0)
      let c := parameter d i a
      let J := Outer.threshold φ + 1
      (|c-1| < J*(coupling i.strength i.ε)^2/i.ε^2 → Alive d i a i.last) ∧
      ∀ l, j ≤ l → l < i.last → Alive d i a (l+1) →
        ¬ Through d φ (Seed.copy W 0) C i a l →
        if l+1 = i.last then
          |c-1| < J*(coupling i.strength i.ε)^2/i.ε^2 →
            ∀ p : Record.Point i.length 2, p.i = i → p.c = c → p.G = 1 →
              m.Encounter W φ s B K p
        else
          let p := q.point (l+1) (q.record i c (l+1))
          |p.c-1| < J*p.g^2/p.i.ε^2 → matrixCube p.G (1/16) ∧ m.Encounter W φ s B K p

def FirstExits : Prop :=
  ∃ β : ℝ, ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup) (C K : ℝ),
    0 < C ∧ β ≤ 10*s.δ ∧ Alarm.MovingProbes m ∧
    m.ReadyBasis φ (2+1) B ∧ m.ReadyBasis φ (q.L+1) B ∧ q.ExitsAt φ W u s m B C K

variable {φ W u q s m} [StandardBorelSpace Ω] [Nonempty Ω]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem evidence {N L : ℝ} {f : UnitTorusL2} {J : ℝ}
    (h : m.EvidenceOn W φ s L B K f N) (p : Record.Point N L)
    (hg : matrixCube p.G (1/16)) (he : m.Encounter W φ s B J p) (hj : J ≤ K)
    {R : (ℕ → Ω) → UnitTorusOperator}
    (hR : R =ᵐ[(Seed.product P : Measure (ℕ → Ω))] RecordContour.original p φ (Seed.copy W 0)) :
    Nonempty (KernelEvidence φ (Seed.copy W 0) f R p.g K β) :=
  h p hg (m.encounter_hit W φ s p (m.encounter_mono W φ s p he hj)) R hR

theorem FirstExits.contacts (h : q.FirstExits φ W u) :
    q.RawContacts φ (Seed.copy W 0) u
      (fun f R g K δ => Nonempty (KernelEvidence φ (Seed.copy W 0) f R g K δ))
      (Outer.threshold φ) := by
  obtain ⟨β,h⟩ := h
  obtain ⟨B,⟨s,m,C,J,hC,hd,hm,h₁,h₂,he⟩,hl⟩ :=
    (h.and_eventually (Method.at_large_lengths W φ β)).exists
  intro f hf K₀ _
  let Y := 2*Real.exp (1/2)+1+auxCost f (contactBound β)
  let K := max (max 88 K₀) (max s.setup.loss.K (max J Y))
  have hk : 88 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hc : s.setup.loss.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hj : J ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hy : Y ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ht := hl s m f (by norm_num : (0:ℝ) ≤ 2) hk hc hd hy hf hm h₁
  have hr := hl s m f q.hL hk hc hd hy hf hm h₂
  refine ⟨C,K,β,(le_max_right _ _).trans (le_max_left _ _),hC,s.beta,?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.mp (scale_tendsto.eventually hr)
  filter_upwards [he,eventually_ge_atTop n] with j hj' hnj
  filter_upwards [hj',Outer.terminal_corridor (u := u),
    (Cutoff.length_tendsto (u := u)).eventually ht,physical_box φ u] with i hi hi' ht' hb
  intro hs a
  obtain ⟨hstart,hstep⟩ := hi hs a
  let c := parameter (q.model φ (Seed.copy W 0)) i a
  refine ⟨fun hfail => le_of_not_gt (fun hm => hfail (hstart hm)),?_⟩
  intro l hjl hli ha hf'
  have hex := hstep l hjl hli ha hf'
  by_cases hh : l+1 = i.last
  · rw [if_pos hh] at hex ⊢
    refine or_iff_not_imp_left.mpr fun hsmall => ?_
    have hs' := lt_of_not_ge hsmall
    let p := terminal i c hi' (hb c hs')
    exact evidence ht' p (fun j k => by change |(1 : KineticMatrix) j k - (1:KineticMatrix) j k| ≤ 1/16; norm_num)
      (hex hs' p rfl rfl rfl) hj (terminal_inverse φ (Seed.copy W 0) i c hi' (hb c hs'))
  · rw [if_neg hh] at hex ⊢
    refine or_iff_not_imp_left.mpr fun hsmall => ?_
    obtain ⟨hg,hp⟩ := hex (lt_of_not_ge hsmall)
    exact evidence (hn (l+1) (hnj.trans (hjl.trans (Nat.le_succ l)))) _ hg hp hj
      (Filter.EventuallyEq.rfl)

end Critical.Trajectory.Chart
