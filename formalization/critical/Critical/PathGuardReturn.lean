import Critical.PathGuardStep
import Critical.PathGuardOff

/-! On an unbounded displacement the return argument now needs
one local comparison and the neighboring clock data at each
uninterrupted step. Uniform clock and matrix ranges follow. -/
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
  (u : ℝ) (q : Chart) {β B : ℝ} (s : Seed.Plan β) (m : Method s.setup)



def Backward (b : Directions) (B C : ℝ) (r : Contact.Rates) : Prop :=
  ∃ K δ t : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ < 1/4 ∧ 0 < t ∧
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (q.plan i).Safe (q.plan i).base → ∀ a,
      let d := q.model φ (Seed.copy W 0)
      let c := parameter d i a
      let J := Outer.threshold φ + 1
      (|c-1| < J*(coupling i.strength i.ε)^2/i.ε^2 → Alive d i a i.last) ∧
      ∀ l, j ≤ l → l < i.last → Alive d i a (l+1) → q.Guard i c (l+1) →
        let X := q.ReturnData φ W b i c l C ∧ q.Adjacent i c l K δ t
        if l+1 = i.last then
          |c-1| < J*(coupling i.strength i.ε)^2/i.ε^2 →
            ∀ p : Record.Point i.length 2, p.i = i → p.c = c → p.G = 1 →
              Method.Survey.NoExit W φ s m r B J p X
        else
          let p := q.point (l+1) (q.record i c (l+1))
          |p.c-1| < J*p.g^2/p.i.ε^2 →
            Method.Survey.NoExit W φ s m r B J p X


variable {φ W u q s m} {C : ℝ} {r : Contact.Rates}

theorem Backward.returns {b : Directions} (h : q.Backward φ W u s m b B C r) :
    q.guarded.ReturnPaths φ W u s m b B C r := by
  obtain ⟨K,δ,c,hK,hδ,hu,hc,h⟩ := h
  filter_upwards [h,Guard.range q u s.beta,
    q.guarded_return (s := s) (m := m) (r := r) (B := B) φ W u hK hδ hu hc] with j hj hg hr
  filter_upwards [hj,hg,hr] with i hi hg hr hs a
  obtain ⟨hstart,hnext⟩ := hi hs a
  refine ⟨fun hsmall => ⟨hstart hsmall,Guard.last ..⟩,?_⟩
  intro l hjl hli ha
  have he := hnext l hjl hli ha.1 ha.2
  dsimp only at he ⊢
  by_cases hk : l+1 = i.last
  · rw [if_pos hk] at he ⊢
    intro hsmall p hp₁ hp₂ hp₃
    exact hr _ l hjl hli ha.2 (he hsmall p hp₁ hp₂ hp₃)
  · rw [if_neg hk] at he ⊢
    intro hsmall
    have hu := hg _ (l+1) (Nat.le_succ_of_le hjl) (lt_of_le_of_ne hli hk) ha.2
    exact ⟨hu.1,hu.2.1,hu.2.2,hr _ l hjl hli ha.2 (he hsmall)⟩

end Critical.Trajectory.Chart
