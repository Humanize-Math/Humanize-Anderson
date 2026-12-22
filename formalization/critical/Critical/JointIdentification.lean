import Critical.NodeIdentification
import Critical.JointApprox

/-! Identification of a stored measurement with the physical mean,
allowing an exponentially small change of scheme. All masks and clocks
are those of the given chart. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)

def ApproxIdentifies (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup) : Prop :=
  ∃ h H : ℝ, 0 < h ∧ 0 ≤ H ∧
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ), Tendsto i atTop (Cutoff.approach u) →
      Tendsto a atTop (𝓝 x) → ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j →
        let p := q.Mark (i n) (a n) j
        ∃ (r : Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i))
          (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
          |(q.testPoint (i n) (a n) j).reading (q.M j) - recordedValue W φ d s m p r hn| ≤
            H * Real.exp (-h*scale j)

theorem approx_identified (hs : q.SinglePath u)
    (hv : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j)
    (ha : q.Alarms φ W u B s m) (he : q.ApproxIdentifies φ W u d B s m)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    q.ApproxMeasurements φ (Seed.copy W 0) u (d.linked s) := by
  obtain ⟨b,H,hb,hH,hh⟩ := he
  refine ⟨b,H,hb,hH,?_⟩
  intro i a x hi hx
  have hn := q.numerical φ W u d s m hs ha hi hx ((q.model φ (Seed.copy W 0)).diverges.comp hi)
  filter_upwards [ht,hn,hh i a x hi hx,hv i a x hi hx] with j h₁ h₂ h₃ h₄
  filter_upwards [h₂,h₃,h₄] with n hh' hr hy
  obtain ⟨v,t⟩ := hh' hy
  obtain ⟨r,h,hval⟩ := hr hy
  let p := q.Mark (i n) (a n) j
  obtain ⟨l,hl⟩ := Method.read W φ d s m p r (h₁ p) v t
  exact ⟨recordedValue W φ d s m p r h,l,hval,hl⟩

variable {q φ W u d s m}

theorem Identifies.approx (h : q.Identifies φ W u d B s m) :
    q.ApproxIdentifies φ W u d B s m := by
  refine ⟨1,0,zero_lt_one,le_rfl,?_⟩
  intro i a x hi hx
  filter_upwards [h i a x hi hx] with j hj
  filter_upwards [hj] with n hn
  intro hg
  obtain ⟨r,hr,he⟩ := hn hg
  refine ⟨r,hr,?_⟩
  rw [he,sub_self,abs_zero,zero_mul]

end Critical.Trajectory.Chart
