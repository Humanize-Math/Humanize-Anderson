import PaperAlignment.SingleRecorded
import PaperAlignment.SingleMeter
import PaperAlignment.SingleReadout
import Critical.JointIdentification

/-! Part II, §19. The absolute mean comparison on the same recorded finite
data and with the same mesh as in the identification of the mass. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance singlePhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))

theorem eventually_absolute :
    ∀ᶠ j in atTop, ∀ (z : Record.Box) (l : (q.point j z).Layers φ W d.C d.s.β)
      (y : ℝ) (h : LocalReading d (q.point j z) l y),
      (∀ a ∈ Finset.range d.s.n, ∀ k ∈ Finset.range d.s.n,
        ∀ i, h.m ≤ i → i < l.k → ∃ o : ActiveRadius d.s.β (scale j),
          ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (MaskedCell d.activity j o
            (relativeMean d.s j (normalProduct P) l i (a+1) (k+1)) t)) →
      ∃ K : Ω × ℝ → Fourier, Measurable K ∧
        (normalProduct P : Measure (Ω × ℝ)).map K = ((q.point j z).law φ W : Measure Fourier) ∧
        Absolute.err (normalProduct P : Measure (Ω × ℝ))
          (paperJ d.s.n d.s.b d.s.β d.s.ι (scale j) ∘ K)
          (fun ω => -((d.s.β * scale j)^(1/4:ℝ)) *
            terminalEntry d.s j (l.layer l.k).start.A ω) ≤
          Real.exp (-d.rates.rate * scale j) := by
  filter_upwards [d.eventually_ready,q.band_parameters φ W d.limits,
    meter_absolute W φ d.activity d.choice,d.s.eventually_paperJ]
    with j hr hp he hJ z l y h hcells
  let x := q.band φ W d.limits j z l (hp z)
  let meter : Meter d.rates j x := {
    m := h.m
    rate := le_rfl
    budget := d.budget
    size := d.size
    distance := h.run hr
    allowance := d.allowance h.gap
    matrix := fun m n => (h.matrix m n).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.gap (by norm_num)) (by norm_num))
    evolution := h.evolution }
  have ho : Observed d.activity meter y :=
    ⟨h.value,h.count.trans (le_max_left _ _),h.cells⟩

  refine ⟨x.spec.model.X,x.spec.model.measurable,x.spec.model.law,?_⟩
  rw [← hJ]
  exact he meter ho hcells

variable {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)

theorem physical_absolute (hs : q.SinglePath u)
    (hv : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j)
    (ha : q.Alarms φ W u B s m) (he : q.ApproxIdentifies φ W u d B s m)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        let p := q.Mark (i n) (a n) j
        ∃ (r : Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i))
          (hn : 0 < (⌊p.i.length⌋₊:ℝ))
          (K : Space Ω → Fourier), Measurable K ∧
          (supply P).map K = (p.law φ (Seed.copy W 0) : Measure Fourier) ∧
          Absolute.err (supply P) (paperJ d.s.n d.s.b d.s.β d.s.ι (scale j) ∘ K)
            (fun ω => -((d.s.β * scale j)^(1/4:ℝ)) * terminalEntry d.s j
              (m.live W φ p.i r B p.c p.kinetic (Readout.reference p) hn r.k).start.A ω) ≤
            Real.exp (-(d.linked s).rates.rate * scale j) := by
  obtain ⟨b,H,hb,hH,hh⟩ := he
  intro i a x hi hx
  have hn := q.numerical φ W u d s m hs ha hi hx ((q.model φ (Seed.copy W 0)).diverges.comp hi)
  filter_upwards [ht,hn,hh i a x hi hx,hv i a x hi hx,
    q.eventually_absolute φ (Seed.copy W 0) (d.linked s)] with j h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₂,h₃,h₄] with n hh' hr hy
  obtain ⟨v,t⟩ := hh' hy
  obtain ⟨r,h,_⟩ := hr hy
  let p := q.Mark (i n) (a n) j
  obtain ⟨l,b,he,hb⟩ := Method.coupled_read W φ d s m p r (h₁ p) v t
  refine ⟨r,h,?_⟩
  have H := h₅ _ l _ b hb
  rw [he] at H
  exact H

end Critical.Trajectory.Chart
