import Critical.JointMarked
import Critical.JointScale

/-! Physical data at a single mass interval. The test at index l may
use a record at the next cutoff. The mark is required only for
resolvents of the actual masked operator. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)

def unscaled (l : ℕ) (z : Record.Box) := -z.reading (q.M l) / (d.s.β*scale l)^(1/4:ℝ)

def Mhold (p z : ℕ → Record.Box) (k l : ℕ) (α A N σ : ℝ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ))
      (h : Response (q.lineOperator φ W d B s m mesh r l hr hn)),
    h.Mark (supply P) (d.s.data l).K (d.s.β*scale l) (scale k) α x r.c) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

def Crossing (j : ℕ) (σ : ℝ) : Prop :=
  ∀ (p z : ℕ → Record.Box) (k l : ℕ), j ≤ l → l ≤ k → k ≤ j+1 →
    matrixCube (q.point k (z k)).G ((10*s.δ)/256) → ∀ A α : ℝ, 1 ≤ A →
    q.Mhold φ W d B s m mesh align p z k l α A (scale j) σ →
    q.HeldCross (q.physicalDirections φ W d B s m mesh align) p z k l α A (scale j) σ

theorem crossing (hB : 0 < B) (norms : Collar.normalized m) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ j in atTop, q.Crossing φ W d B s m mesh align j σ := by
  obtain ⟨T,ht⟩ := s.setup.good
  obtain ⟨D,hd⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop D),
    scale_tendsto.eventually (eventually_ge_atTop (8*(q.L+1+B+1)+2)),
    Secant.held_mass_scale s.beta hσ] with j h₁ h₂ h₃ hscale
  intro p z k l h₄ h₅ h₆ hnear A α hA hh
  let r := q.point k (z k)
  have hlo : scale l ≤ r.i.length := (scale_mono h₅).trans r.size.length.ge
  have hhi : r.i.length ≤ 2*scale l := by
    rw [r.size.length,mul_comm,← scale_succ]
    exact scale_mono (h₆.trans (Nat.succ_le_succ h₄))
  have good := ht (scale l) (h₁.trans (scale_mono h₄)) r.i hlo
  have fit := hd (scale l) (h₂.trans (scale_mono h₄)) r.i hlo
  have hp : Seed.Principal r.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hnear a b).trans (by linarith only [s.small])
  have hr := Seed.mesh s.setup (add_nonneg q.hL zero_le_one) hB
    (h₃.trans (scale_mono h₄)) hlo hhi
  obtain ⟨hm,hx,hy⟩ := hh
  have he := hscale l (h₅.trans h₆)
  exact ⟨q.marked_slope φ W d B s m mesh r l hr good.2.1.1 hB fit hp good hnear norms
      (hm hr good.2.1.1),
    he _ _ _ (zero_le_one.trans hA) hx,he _ _ _ (zero_le_one.trans hA) hy⟩

end Critical.Trajectory.Chart
