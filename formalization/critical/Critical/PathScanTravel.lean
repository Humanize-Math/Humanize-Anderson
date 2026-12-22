import Critical.ContactArcScan
import Critical.PathArcResult

/-! Continuation outside every fixed bounded displacement window.
Only the same two radii and the real-axis reset paths enter the
return estimate. -/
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


def ReturnData (b : Directions) (i : Cutoff) (c : ℝ) (l : ℕ) (C : ℝ) : Prop :=
  q.valid i c l ∧
  q.TwoRadii b i c l (C/7 * scale l ^ (-q.η)) (C/8 * Real.exp (-q.massRate * scale l)) ∧
  RealAxis.Resets φ (Seed.copy W 0) (q.vertex φ (Seed.copy W 0) i c l)
    (q.vertex φ (Seed.copy W 0) i c (l+1)) (scale l) C q.rate

theorem returns {C : ℝ} (hC : 0 < C) (hr : 0 < q.rate) (hs : 20*q.rate ≤ 1) (hp : 0 < q.η) :
    ∀ᶠ l in atTop, ∀ {i : Cutoff} {a : ℝ} {b : Directions}, l < i.last →
      q.ReturnData φ W b i (parameter (q.model φ (Seed.copy W 0)) i a) l C →
      Through (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) C i a l := by
  have hh := ((tendsto_rpow_neg_atTop hp).comp scale_tendsto).const_mul (C/7)
  simp only [Function.comp_def,mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    scale_tendsto.eventually (RealAxis.eventual_resets (φ := φ) (W := Seed.copy W 0)
      hr hs hC)] with l hl hres
  rintro i a b hi ⟨hv,ht,he⟩
  refine ⟨hv,ht.step φ (Seed.copy W 0) hi hC hl.le,?_⟩
  rw [vertex_eq,vertex_eq]
  exact (hres he).mesh

def ScansAt (b : Directions) (B C K : ℝ) (t : Method.Survey W φ s m 2 B)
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
              t.Scan K J p X
        else
          let p := q.point (l+1) (q.record i c (l+1))
          |p.c-1| < J*p.g^2/p.i.ε^2 → matrixCube p.G (1/16) ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 ∧
            w.Scan K J p X

variable {φ W u q s m} {C : ℝ}

theorem ScansAt.leaves {b : Directions} {t : Method.Survey W φ s m 2 B}
    {w : Method.Survey W φ s m q.L B} (h : q.ScansAt φ W u s m b B C K t w)
    (hT : TalentiSharpSobolev4) (hC : 0 < C) (hr : 0 < q.rate)
    (hs : 20*q.rate ≤ 1) (hp : 0 < q.η) :
    q.LeavesAt φ W u s m B C K t w := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (scale_tendsto.eventually (w.reaches hT))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (q.returns φ W hC hr hs hp)
  have he : 0 < 2*β/1000 := by have := s.beta; positivity
  filter_upwards [h,eventually_ge_atTop n,eventually_ge_atTop k] with j hj hnj hkj
  filter_upwards [hj,(Cutoff.length_tendsto (u := u)).eventually (t.reaches hT),
    Seed.defect he] with i hi ht hy
  intro hsafe a
  obtain ⟨hstart,hstep⟩ := hi hsafe a
  refine ⟨hstart,?_⟩
  intro l hjl hli ha hf
  have hex := hstep l hjl hli ha
  dsimp only at hex
  have hfail := mt (@hk l (hkj.trans hjl) i a b hli) hf
  by_cases hh : l+1 = i.last
  · rw [if_pos hh] at hex ⊢
    intro hsmall p hi' hc hg
    refine ht p K (Outer.threshold φ + 1) ?_ ?_ (hex hsmall p hi' hc hg) hfail
    · simpa only [hg,Matrix.det_one,Real.sqrt_one,mul_one,hi'] using hy
    · rw [Record.Point.g,hc,hi']
      exact hsmall.le
  · rw [if_neg hh] at hex ⊢
    intro p hsmall
    obtain ⟨hg,hx,hp⟩ := hex hsmall
    exact ⟨hg,hn (l+1) (hnj.trans (hjl.trans (Nat.le_succ l))) p K (Outer.threshold φ+1)
      hx hsmall.le hp hfail⟩

end Critical.Trajectory.Chart
