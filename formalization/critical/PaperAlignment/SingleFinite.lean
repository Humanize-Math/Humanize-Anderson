import PaperAlignment.SingleRepresentation
import PaperAlignment.SinglePhysical

/-! Part II, §19. Finite mass concentration on the actual physical endpoint. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance singleFiniteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))

variable {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)
open Single ProbabilityTheory

def TerminalVariance (B : ℝ) : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      q.Genuine (i n) (a n) j →
      let p := q.Mark (i n) (a n) j
      ∃ (r : Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i))
        (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
        let Z := terminalEntry d.s j
          (m.live W φ p.i r B p.c p.kinetic (Readout.reference p) hn r.k).start.A
        MemLp Z 2 (supply P) ∧ variance Z (supply P) ≤ C/scale j

theorem finite_concentration (hs : q.SinglePath u)
    (hv : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j)
    (ha : q.Alarms φ W u B s m) (he : q.TerminalVariance φ W u d s m B)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∃ D : ℝ, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        deviation ((q.Mark (i n) (a n) j).law φ (Seed.copy W 0))
          (paperJ d.s.n d.s.b d.s.β d.s.ι (scale j)) ≤ D*scale j ^ (-(1/4:ℝ)) := by
  intro i a x hi hx
  obtain ⟨C,hC,hh⟩ := he i a x hi hx
  have hn := q.numerical φ W u d s m hs ha hi hx ((q.model φ (Seed.copy W 0)).diverges.comp hi)
  refine ⟨2*(1+d.s.β^(1/4:ℝ)*Real.sqrt C),?_⟩
  filter_upwards [ht,hn,hh,hv i a x hi hx,
    q.eventually_absolute φ (Seed.copy W 0) (d.linked s),
    exp_le_quarter (d.linked s).rates.rate_pos] with j h₁ h₂ h₃ h₄ h₅ h₆
  filter_upwards [h₂,h₃,h₄] with n hh' hr hy
  obtain ⟨v,t⟩ := hh' hy
  obtain ⟨r,h,hZ,hvar⟩ := hr hy
  let p := q.Mark (i n) (a n) j
  obtain ⟨l,b,he,hb⟩ := Method.coupled_read W φ d s m p r (h₁ p) v t
  have H := h₅ _ l _ b hb
  rw [he] at H
  obtain ⟨K,hK,hlaw,herr⟩ := H
  obtain ⟨hc,_,hbd⟩ := paperJ_bounded d.s.n d.s.b d.s.β d.s.ι (scale j)
  refine (finite_deviation hc hbd hK hlaw hZ hvar herr).trans ?_
  rw [show (d.linked s).s.β = d.s.β by rfl,power_balance s.beta (scale_pos j) hC,mul_assoc (2:ℝ) (1+_),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₆ le_rfl) (by norm_num)

end Critical.Trajectory.Chart
