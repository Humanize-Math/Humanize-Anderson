import PaperAlignment.ShortRecord

/-! Section 13, Lemma shorttest. The conclusion compares expectations
of the original, unmodified entries, uniformly over all tests. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)

open Alarm Spatial
variable [StandardBorelSpace Ω] [Nonempty Ω]

def ShortAtPoint {j : ℕ} (p : Record.Point (scale j) L) (B b T C γ : ℝ) : Prop :=
  ∃ (h : Available W φ d q m p B) (hv : RecordValid d q p)
    (ha : RecordBound W φ d q m p B) (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
    Nonempty (Mesh q.setup (scale j) (micro (L+1) B p.i)) ∧
    ∀ r : Mesh q.setup (scale j) (micro (L+1) B p.i),
      ShortStatement W φ (experiment W φ d q m p h hv ha r hp) b T C γ

theorem paper_shorttest (hl : 0 ≤ L) (hd₀ : 63 ≤ d.power) (hu : d.s.β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan d.s.β) (m : Method q.setup), Family m → 103 < m.H →
      m.ReadyBasis φ (L+1) B → d.s.β ≤ 10*q.δ → q.δ ≤ d.s.β →
      ∀ A J T b : ℝ, 50*d.s.β < b → b ≤ 1 →
      ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) L,
      PointBounds p d.s.β J → RecordedStrip W φ d q m p B A →
      ShortAtPoint W φ d q m p B b T C γ := by
  filter_upwards [available W φ d hl hd₀,eventually_gt_atTop (0:ℝ)] with B h₀ hB
  intro q m d₀ hh hr hd hδ A J T b hb hb'
  obtain ⟨C,γ,hc,hγ,hs⟩ := experiment_short W φ (L:=L) d q m d₀.moving hb hb' T B
  refine ⟨C,γ,hc,hγ,?_⟩
  filter_upwards [hs,h₀ q m hr,record_bounds W φ d q m hl d₀ hh hB hd hδ hu A J,
    scale_tendsto.eventually (Record.eventual_parameters φ (Seed.copy W 0) L q.beta q.beta)]
    with j hs h₀ h₁ h₂
  intro p hp hcap
  have h := h₀ p
  obtain ⟨hv,ha⟩ := h₁ p h hp hcap
  exact ⟨h,hv,ha,h₂ p,h.layers.1.grid_exists,fun r => hs p h hv ha r (h₂ p)⟩

/-- In particular, take the intermediate radius w = exp(-d.s.b*N) and
use a constructed method and probe family. -/
theorem constructed_shorttest (hl : 0 ≤ L) (hd₀ : 63 ≤ d.power)
    (hu : d.s.β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan d.s.β) (m : Method q.setup),
      d.s.β ≤ 10*q.δ ∧ q.δ ≤ d.s.β ∧ m.ReadyBasis φ (L+1) B ∧
      ∀ A J T : ℝ, ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ j in atTop,
      ∀ p : Record.Point (scale j) L, PointBounds p d.s.β J → RecordedStrip W φ d q m p B A →
      ShortAtPoint W φ d q m p B d.s.b T C γ := by
  filter_upwards [paper_shorttest W φ d hl hd₀ hu] with B he
  have hβ := d.positive
  obtain ⟨q,m,hd,hδ,_,_,_,_,_,hh,_,hb,_,⟨d₀⟩,_⟩ :=
    Method.common_basis φ L B (fun _ : Fin 1 => pulse φ) (Density.normalize φ)
      (g := d.s.β) (M := 24) (K := 1) (C := 1) (H := 104)
      hβ hu hβ (by linarith) le_rfl zero_lt_one zero_lt_one (by norm_num)
  have ht := d.stopping
  unfold Critical.Budget.tau at ht
  exact ⟨q,m,hd,hδ,hb,fun A J T =>
    he q m d₀ (by linarith only [hh]) hb hd hδ A J T d.s.b (by linarith only [ht,hβ]) d.upper⟩

#print axioms paper_shorttest
#print axioms constructed_shorttest

end Critical.Shield.Method
