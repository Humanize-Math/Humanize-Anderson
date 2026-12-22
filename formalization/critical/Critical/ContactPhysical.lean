import Critical.ContactStudy
import Critical.ContactExits

/-! Identification of the two first hits via physical tests at earlier
indices. Both cases use uniform thresholds on the length alone. -/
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

def StoppedAt (B C K : ℝ) (t : Method.Study W φ s m 2 B)
    (w : Method.Study W φ s m q.L B) : Prop :=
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
              t.FirstHit K p
        else
          let p := q.point (l+1) (q.record i c (l+1))
          |p.c-1| < J*p.g^2/p.i.ε^2 → matrixCube p.G (1/16) ∧ w.FirstHit K p

def PhysicalExits : Prop :=
  ∃ β : ℝ, ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup) (C K : ℝ)
    (t : Method.Study W φ s m 2 B) (w : Method.Study W φ s m q.L B),
    0 < C ∧ β ≤ 10*s.δ ∧ m.ReadyBasis φ (2+1) B ∧ m.ReadyBasis φ (q.L+1) B ∧
      q.StoppedAt φ W u s m B C K t w

variable {φ W u q s m} {C : ℝ}

theorem StoppedAt.exits {t : Method.Study W φ s m 2 B} {w : Method.Study W φ s m q.L B}
    (h : q.StoppedAt φ W u s m B C K t w) (hT : TalentiSharpSobolev4) :
    q.ExitsAt φ W u s m B C K := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (scale_tendsto.eventually (w.encounters hT))
  filter_upwards [h,eventually_ge_atTop n] with j hj hnj
  filter_upwards [hj,(Cutoff.length_tendsto (u := u)).eventually (t.encounters hT)] with i hi ht
  intro hs a
  obtain ⟨hstart,hstep⟩ := hi hs a
  refine ⟨hstart,?_⟩
  intro l hjl hli ha hf
  have hex := hstep l hjl hli ha hf
  by_cases hh : l+1 = i.last
  · rw [if_pos hh] at hex ⊢
    intro hsmall p hi' hc hg
    exact ht p K (hex hsmall p hi' hc hg)
  · rw [if_neg hh] at hex ⊢
    intro p hsmall
    obtain ⟨hg,hp⟩ := hex hsmall
    exact ⟨hg,hn (l+1) (hnj.trans (hjl.trans (Nat.le_succ l))) p K hp⟩

theorem PhysicalExits.exits (h : q.PhysicalExits φ W u) (hT : TalentiSharpSobolev4) :
    q.FirstExits φ W u := by
  obtain ⟨β,hh⟩ := h
  refine ⟨β,hh.mono ?_⟩
  rintro B ⟨s,m,C,K,t,w,hC,hd,h₁,h₂,he⟩
  exact ⟨s,m,C,K,hC,hd,t.moving,h₁,h₂,he.exits hT⟩

end Critical.Trajectory.Chart
