import Critical.ContactLocalScan
import Critical.PathScanTravel

/-! The same constants control physical and recorded contacts, with
no restriction on the mass displacement. -/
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


def LocalScansAt (b : Directions) (B C : ℝ) (r : Contact.Rates) (t : Method.Survey W φ s m 2 B)
    (w : Method.Survey W φ s m q.L B) : Prop :=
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
              t.LocalScan r J p X
        else
          let p := q.point (l+1) (q.record i c (l+1))
          |p.c-1| < J*p.g^2/p.i.ε^2 → matrixCube p.G (1/16) ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 ∧
            w.LocalScan r J p X

variable {φ W u q s m} {C : ℝ} {r : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem LocalScansAt.scans {b : Directions} {t : Method.Survey W φ s m 2 B}
    {w : Method.Survey W φ s m q.L B} (h : q.LocalScansAt φ W u s m b B C r t w) :
    q.ScansAt φ W u s m b B C r.K t w := by
  let J := Outer.threshold φ + 1
  obtain ⟨n,hn⟩ := eventually_atTop.mp (scale_tendsto.eventually (w.local_scan r J))
  filter_upwards [h,eventually_ge_atTop n] with j hj hnj
  filter_upwards [hj,(Cutoff.length_tendsto (u := u)).eventually (t.local_scan r J)] with i hi ht
  intro hs a
  obtain ⟨hstart,hstep⟩ := hi hs a
  refine ⟨hstart,?_⟩
  intro l hjl hli ha
  have he := hstep l hjl hli ha
  dsimp only at he ⊢
  by_cases hh : l+1 = i.last
  · rw [if_pos hh] at he ⊢
    intro hsmall p hi' hc hg
    exact ht p (he hsmall p hi' hc hg)
  · rw [if_neg hh] at he ⊢
    intro hsmall
    obtain ⟨hg,hx,hscan⟩ := he hsmall
    exact ⟨hg,hx,hn (l+1) (hnj.trans (hjl.trans (Nat.le_succ l))) _ hscan⟩

end Critical.Trajectory.Chart
