import Critical.RollingLaw

/-! The two physical laws agree on the fixed-reference reading,
even for a schedule whose microscopic time is chosen on a different
integer strip from the physical length. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}


  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c t : ℝ} {a : Course (Space Ω) m}

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (y : Contact (Space Ω) β)

def restoredContact : Contact (ℕ → Ω) β where
  s := y.s
  b := restrictSample (restore_measurable W) y.b
  a := y.a
  principal := y.principal
  pos := y.pos
  gap z := y.gap (restore W z)

theorem restore_fixed (z : ℕ → Ω) :
    (restoredContact W y).fixedG z = y.fixedG (restore W z) := by
  by_cases hn : Screen.Near y.a β ∧ β ≤ 1
  · exact ((restoredContact W y).fixed_spec hn.1 hn.2 z).1.unique
      (y.fixed_spec hn.1 hn.2 _).1
  have hn' : ¬ (Screen.Near (restoredContact W y).a β ∧ β ≤ 1) := hn
  rw [Contact.fixedG,Contact.fixedG,dif_neg hn',dif_neg hn]

theorem restore_physical {Y : Type} [MeasurableSpace Y]
    {T : Space Ω → Y} (ht : Measurable T)
    (he : (Seed.product P : Measure (ℕ → Ω)).map (T ∘ restore W) = (supply P).map T)
    (b : Sample Y) (hg : ∀ x, b.A (T x) = y.b.A x) :
    (restoredContact W y).physicalMean (Seed.product P : Measure (ℕ → Ω)) =
      y.physicalMean (supply P) := by
  let e := torusOperatorMode 1 (0:Grid 4)
  have hh : (∫ z, (⟪e,y.fixedG (restore W z) e⟫_ℂ).re ∂(Seed.product P : Measure (ℕ → Ω))) =
      ∫ x, (⟪e,y.fixedG x e⟫_ℂ).re ∂supply P := by
    by_cases hn : Screen.Near y.a β ∧ β ≤ 1
    · refine tape_integral ht (restore_measurable W) he b (Screen.iso.L y.s) y.fixedG ?_ e
      intro x
      rw [hg]
      exact (y.fixed_spec hn.1 hn.2 x).1
    simp [Contact.fixedG,hn]
  unfold Contact.physicalMean
  simp only [restore_fixed]
  rw [show torusOperatorMode 1 (0:Grid 4) = e from rfl,hh]
  rfl

variable {τ n : ℝ} {j : ℕ}

theorem phase_live (φ : UnitTorusMollifier) (m : Method q.setup)
    (p : Cutoff) (r : Mesh q.setup N τ) (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
    (hn : 0 < n) (h : y.b = (m.live W φ p r B c d a hn j).start) :
    phaseMean W β y.a y.b (-y.s) = y.physicalMean (supply P) := by
  have ha : Realizes W y.a y.b (-y.s) (restoredContact W y) := ⟨(neg_neg _).symm,rfl,rfl⟩
  rw [← ha.mean]
  apply restore_physical W y (m.data_measurable W φ p r j)
    (m.restore_law W φ p r j) (m.startAt p r B c d a hn j j)
  intro x
  rw [h]
  exact m.same_start W φ p r B c d a hn j j le_rfl x

end Critical.Shield.Method.Vary
