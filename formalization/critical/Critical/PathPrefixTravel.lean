import Critical.ContactVolumePrefix
import Critical.PathLocalTravel

/-! Separate the uniform estimates on capped prefixes from the
return argument for a path on which there is no exit. -/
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


def ReturnPaths (b : Directions) (B C : ℝ) (r : Contact.Rates) : Prop :=
  ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (q.plan i).Safe (q.plan i).base → ∀ a,
      let d := q.model φ (Seed.copy W 0)
      let c := parameter d i a
      let J := Outer.threshold φ + 1
      (|c-1| < J*(coupling i.strength i.ε)^2/i.ε^2 → Alive d i a i.last) ∧
      ∀ l, j ≤ l → l < i.last → Alive d i a (l+1) →
        let X := q.ReturnData φ W b i c l C
        if l+1 = i.last then
          |c-1| < J*(coupling i.strength i.ε)^2/i.ε^2 →
            ∀ p : Record.Point i.length 2, p.i = i → p.c = c → p.G = 1 →
              Method.Survey.NoExit W φ s m r B J p X
        else
          let p := q.point (l+1) (q.record i c (l+1))
          |p.c-1| < J*p.g^2/p.i.ε^2 → matrixCube p.G (1/16) ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 ∧
            matrixCube p.G (1/Real.sqrt p.i.length) ∧
            Method.Survey.NoExit W φ s m r B J p X

variable {φ W u q s m} {C : ℝ} {r : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]


theorem ReturnPaths.local_scans {b : Directions} {t : Method.Survey W φ s m 2 B}
    {w : Method.Survey W φ s m q.L B} {a z : Method.TailRange}
    (h : q.ReturnPaths φ W u s m b B C r)
    (ht : t.PrefixEstimates r a (Outer.threshold φ + 1))
    (hw : w.PrefixEstimates r z (Outer.threshold φ + 1)) :
    q.LocalScansAt φ W u s m b B C r t w := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (scale_tendsto.eventually hw.scan)
  have he : 0 < 2*β/1000 := by have := s.beta; positivity
  filter_upwards [h,eventually_ge_atTop n] with j hj hnj
  filter_upwards [hj,(Cutoff.length_tendsto (u := u)).eventually ht.scan,
    Seed.defect he] with i hi ht hy
  intro hs x
  obtain ⟨hstart,hstep⟩ := hi hs x
  refine ⟨hstart,?_⟩
  intro l hjl hli ha
  have hh := hstep l hjl hli ha
  dsimp only at hh ⊢
  by_cases hu : l+1 = i.last
  · rw [if_pos hu] at hh ⊢
    intro hsmall p hi' hc hg
    refine ht p ?_ ?_ ?_ (hh hsmall p hi' hc hg)
    · rw [Record.Point.g,hc,hi']
      exact hsmall
    · simpa only [hg,Matrix.det_one,Real.sqrt_one,mul_one,hi'] using hy
    · rw [hg]
      intro i j
      rw [sub_self,abs_zero]
      positivity
  · rw [if_neg hu] at hh ⊢
    intro hsmall
    obtain ⟨hg,hx,hnear,hscan⟩ := hh hsmall
    exact ⟨hg,hx,hn (l+1) (hnj.trans (hjl.trans (Nat.le_succ l))) _ hsmall hx hnear hscan⟩

end Critical.Trajectory.Chart
