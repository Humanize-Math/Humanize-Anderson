import PaperAlignment.SingleEvaluation
import PaperAlignment.SingleRelativeLift
import Critical.RecordedReadout

/-! Part II, §19. Absolute comparison with the random, undamped terminal
entry on the same canonical sample as the physical kernel. -/
noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory Finset FixedMass PAM4D Absolute
open scoped FixedMass InnerProductSpace
local instance singleMeterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c D a : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ} {b : Activation r}
  {x : Record.Band φ W (scale i) D r.t a} {record : ℝ}

/-- The normalized effective entry Z at the physical cap, without centering. -/
def terminalEntry {Z : Type*} (s : Schedule c) (i : ℕ) (A : Z → Hamiltonian) (ω : Z) :=
  ((s.data i).K⁻¹)^2 * (observation s i A 0 0 ω - (s.data i).K)

def LinkedMasks (b : Activation r) (y : Meter r i x) : Prop :=
  ∀ j ∈ range s.n, ∀ k ∈ range s.n, ∀ l, y.m ≤ l → l < x.layers.k →
    ∃ q : ActiveRadius s.β (scale i), ∀ t ∈ Set.Icc (0:ℝ) 1,
      Nonempty (MaskedCell b i q
        (relativeMean s i (normalProduct P) x.layers l (j+1) (k+1)) t)

theorem meter_absolute (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b : Activation r) (z : Choice s r) :
    ∀ᶠ i in atTop, ∀ {D a record : ℝ} {x : Record.Band φ W (scale i) D r.t a}
      (y : Meter r i x), Observed b y record → LinkedMasks b y →
      err (normalProduct P : Measure (Ω × ℝ)) ((s.data i).read ∘ x.spec.model.X)
        (fun ω => -((s.β*scale i)^(1/4:ℝ)) *
          terminalEntry s i (x.atLayer x.layers.k).A ω) ≤ Real.exp (-r.rate*scale i) := by
  filter_upwards [z.eventually,b.eventually (Ω × ℝ),b.total,r.eventually (Ω × ℝ),
    Collar.Node.small s, scale_tendsto.eventually (eventually_ge_atTop (4:ℝ))]
    with i hz hact htotal he hs hi D a record x y h hlift
  obtain ⟨E,hm,hp,hg⟩ := y.source.recover hz.1 hz.2
  have hl (j) (hj : j ∈ range (s.data i).n) (k) (hk : k ∈ range (s.data i).n) :
      Nonempty (MaskedLift b i (normalProduct P) x.layers y.m (j+1) (k+1)) :=
    MaskedLift.of_cells (mul_le_mul_of_nonneg_right h.2.1 (scale_pos i).le)
      (h.2.2 j hj k hk)
  let d : NodeData (Ω × ℝ) r i (x.p.law φ W) record := {
    ν := normalProduct P
    ρ := normalProduct P
    kernel := x.spec.model.X
    measurable := x.spec.model.measurable
    law := x.spec.model.law
    left := y.left.A
    right := (x.atLayer x.layers.k).A
    left_aux := y.ends.left_aux
    right_aux := y.ends.right_aux
    final := y.ends.final
    normalization := h.1
    positive := fun j hj k hk => hact ((hl j hj k hk).some.active y.distance.stop)
    bad := E
    bad_meas := hm
    rare := hp
    good := hg }


  let q := d.evaluation (he d.estimates)
  have hc : Linked q.pair := by
    intro j hj k hk
    exact relative_lift y.distance.stop (mul_le_mul_of_nonneg_right h.2.1 (scale_pos i).le)
      hi hs htotal (hlift j hj k hk)
  have ht := absolute_accuracy q hc
  have ha : massSample q = (fun ω => -((s.β*scale i)^(1/4:ℝ)) *
      terminalEntry s i (x.atLayer x.layers.k).A ω) := by
    funext ω
    rw [massSample,mul_assoc]
    rfl
  rw [ha] at ht
  exact ht

end Critical.Readout
